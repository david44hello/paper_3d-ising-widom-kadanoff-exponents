# What to read

This folder proves in Lean 4 the real-variable arguments by which the paper determines the critical exponents of the three-dimensional Ising model on both sides of the critical point: Theorem 1.1 (i)–(iii) (equivalently Theorem 2.1), Theorem 1.2 (equivalently Theorem 3.30), Theorem 4.1, Corollary 1.3, the bounds `E ≤ 3 − 2Δ < 2` and `E ≤ 1 + 2Δ` of Remarks 1.4 and 4.2, Proposition 2.7, the lower bounds of Proposition 3.2, Lemma 3.3, the exponent form of Proposition 4.5, and Proposition 4.9. The Ising model on `ℤ³`, its Gibbs states, random currents and the critical conformal field theory are not in Lean's library and are not built here. The paper's objects enter as real functions, and the cited results, the standard properties of the Ising model, and the Ising-model estimates of the paper that each proof uses enter its statement as explicit, named hypotheses. No theorem uses an axiom other than Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says that a claim is not formalized.

## The definitions

`IsingScalingLaws/Defs/Basic.lean`:

- All exponent statements are logarithmic. `LogLower f a` says `f t ≥ t^(a + ε)` for all small `t > 0`, for every `ε > 0`; `LogUpper f a` says `f t ≤ t^(a − ε)`; `LogExp f a` is both, that is `f t = t^(a + o(1))` as `t ↓ 0`. `PowerDecay A p` says `A_n = n^(−p + o(1))` as `n → ∞`. `BoundedAboveBelow f` says that `f` lies between two positive constants for all small `t > 0`, and `SuperPolySmall f` that `f t ≤ t^q` for all small `t`, for every `q > 0`.
- The exponents, from the spin dimension `Δ` and the least positive even dimension `E`: `ν = 1/(3 − E)`, `γ = (3 − 2Δ)ν`, `β_mag = νΔ`, `δ = (3 − Δ)/Δ`, `η = 2Δ − 1` and `α = (2 − 3ν)_+`.
- `windowRadius` is `r = ⌊t^(−ν + a)⌋`.

`IsingScalingLaws/Defs/Hypotheses.lean` names the inputs. The functions are the averaged critical two-point function `A_r`, the spontaneous magnetization `M(β)`, the surface tension `τ(β)`, the correlation length `ξ` below `β_c`, the truncated correlation length `ξ'` and susceptibility `χ'` above `β_c`, the axial truncated two-point function `T_β(n e₁)` and its box sums `χ_T(R)`, the specific heat `C` below `β_c`, the energy fluctuation `S⁺` above `β_c`, the energy per bond `u`, and the shell sums `K(β, n)` of the bond–bond covariances over the bonds at maximum-norm distance `n` from the reference bond. Theorem 2.1(iii) is stated for an arbitrary family of pairs of bonds with their distances.

`IsingScalingLaws/Defs/Prop38.lean` states Proposition 3.8 in its printed rounded-scale form, `ξ'/(1 + log(2 + ξ')) ≤ C r t^(−b) √A_l / M(β_c + t)` under the regularity condition (3.7), with `r = ⌊t^(−ν + α)⌋`, `l = ⌊r^(1 − 2κ)⌋` and the parameter margin `Δ(α + 2κ(ν − α)) < b` that the proof of Lemma 3.9 uses.

`IsingScalingLaws/Defs/LocalHeating.lean` states two estimates from the proof of Proposition 3.29: `PolynomialAxial`, Lemma 3.28 on the axis (for every `ε > 0`, `D > ν + ε` and `q > 0`, `T_{β_c + t}(n e₁) ≤ t^q` for `t^(−ν − ε) ≤ n ≤ t^(−D)` and all small `t`), and `LocalHeatingBound`, the pinning and coupling-lowering bound `M(β_c + t) − M(β_c + u) ≤ 26 B² T_{β_c + u}(B e₁) + C t^(1 + a)(r^(3 − E + ε) √A_r + B³ r^(−E + ε) √A_r)` with `u = t − t^(1 + a)`, `B = ⌈t^(−ν − a/5)⌉` and `r = ⌊t^(−ν + α)⌋`.

## Proved

Each item names the theorem, its main inputs, and what it proves. The complete list of hypotheses of each theorem is its statement in `Paper/Statements.lean` and its row of CLAIM_MAP.tsv.

Main results:

- **Theorem 1.1(i) = Theorem 2.1(i)** (`thm_2_1_i`). Inputs: the dimension bounds; display (2.1) (the specific heat as a sum of nonnegative shells); Proposition 2.5 and Lemma 2.4 summed over shells; the pointwise majorant behind display (2.2) with the correlation length of [Goel, Theorem 1.1]; the trivial shell bound; the diagonal bound `1 − u² ≥ c`; the energy integral `u(β_c) − u(β_c − t) = (1/3)∫_0^t C(β_c − s) ds`. Proves: `C(β_c − t) = t^(−α + o(1))`, `u(β_c) − u(β_c − t) = t^(1 − α + o(1))`, and that `C(β_c − t)` stays between two positive constants when `E > 3/2`.
- **Theorem 1.1(ii) = Theorem 2.1(ii)** (`thm_2_1_ii`). Inputs: those of (i) on the ordered side, with `S⁺` in place of `C`; the far-tail bound of Lemma 3.3; the integration inequality (2.3); the display in the proof of Proposition 2.7; Propositions 3.8 and 3.29 with the monotonicity and positivity of `M`, which give the upper bound for `ξ'`. Proves: `S⁺(β_c + t) = t^(−α + o(1))`, `u(β_c + t) − u(β_c) = t^(1 − α + o(1))`, that the bonds at distance at least `t^(−ν − b)` contribute less than every power of `t` for each `b > 0`, and boundedness when `E > 3/2`.
- **Theorem 1.1(iii) = Theorem 2.1(iii)** (`thm_2_1_iii`). Input: Proposition 2.5 for single pairs of bonds. Proves: for fixed `κ, ε > 0`, `n^(−2E − ε) ≤ Cov(B_b, B_b') ≤ n^(−2E + ε)` uniformly for pairs at distance `n₀ ≤ n ≤ t^(−ν + κ)`, on both sides.
- **Theorem 1.2 = Theorem 3.30** (`thm_1_2`; `thm_1_2_rounded` with Proposition 3.8 in its printed rounded-scale form; `thm_1_2_deep`, which also replaces Proposition 3.29 by the two estimates of `Defs/LocalHeating.lean`). Inputs: the axial moment representation `T_β(n e₁) ≤ T_β(0) e^(−n/ξ')`; the window inputs of the proof of Proposition 3.2; Lemma 3.1; the box and tail inputs of Lemma 3.3; Propositions 3.8 and 3.29 (or their replacements); the monotonicity and positivity of `M`, and in the two deeper forms `M(β_c + t) = t^(νΔ + o(1))` ([GoelOrd, Theorem 1.1(i)]); display (1.4) of [Goel]. Proves: `ξ'(β_c + t) = t^(−ν + o(1))` and `χ'(β_c + t) = t^(−γ + o(1))`.
- **Theorem 4.1** (`thm_4_1`). Inputs: the estimate `τ ≤ C r^(−2)` of Proposition 4.5; the integrated column bound of the proof of Proposition 4.9; `M(β_c + t) = t^(νΔ + o(1))` ([GoelOrd, Theorem 1.1(i)]); display (1.4) of [Goel]. Proves: `τ(β_c + t) = t^(2ν + o(1))`, Widom's law `μ = (d − 1)ν`.
- **Corollary 1.3** (`cor_1_3_a`, `cor_1_3_b`): the Fisher, Widom and both hyperscaling identities, and the Rushbrooke, Griffiths and Josephson relations as identities when `E ≤ 3/2` and as strict inequalities when `E > 3/2`, after substituting the exponents. That the exponents of the functions are these values is Theorems 1.1, 1.2 and 4.1, together with the cited results [GoelOrd, Theorem 1.1] for `β_mag` and [LMX, Corollary 1.2] for `δ`.
- **Remarks 1.4 and 4.2** (`rem_1_4_E_le_three_sub_two_delta`, `rem_4_2`): `E ≤ 3 − 2Δ < 2`, from the mean-field bound `M(β_c + t) ≥ c t^(1/2)` of [DCT, Theorem 2.1(1)] and `M(β_c + t) = t^(νΔ + o(1))`; and `τ(β_c + t) ≥ t^(1 + 2νΔ + o(1))` and `E ≤ 1 + 2Δ`, from `dτ/dβ ≥ 2M²` ([AizIII, Theorem 8.2, (8.8)]) and Proposition 4.5.

Steps:

- **Proposition 2.7** (`prop_2_7`): `u(β_c + t) − u(β_c) ≤ t^(1 − α − o(1))` from the display in its proof.
- **Proposition 3.2** (`prop_3_2`): `ξ'(β_c + t) ≥ t^(−ν + o(1))` and `χ'(β_c + t) ≥ t^(−γ + o(1))`.
- **Lemma 3.3** (`lemma_3_3_chi`, `lemma_3_3_tail`): if `ξ'(β_c + t) ≤ t^(−ν − o(1))` then `χ'(β_c + t) ≤ t^(−γ − o(1))`, and the far bonds contribute to `S⁺` less than every power of `t`.
- **Theorem 3.30, upper bound** (`thm_3_30_xi_upper`): `ξ'(β_c + t) ≤ t^(−ν − o(1))` from Propositions 3.8 and 3.29.
- **Proposition 3.8, bridge** (`prop_3_8_bridge`): the rounded-scale form implies the form used by `thm_3_30_xi_upper`.
- **Proposition 3.29** (`prop_3_29_bridge`): `M(β_c + t − t^(1 + a)) / M(β_c + t) → 1` for every `a > 0`, from the two estimates of `Defs/LocalHeating.lean`, `M(β_c + t) = t^(νΔ + o(1))` and display (1.4) of [Goel]: the last step of the printed proof.
- **Proposition 4.5, exponent form** (`prop_4_5`) and **Proposition 4.9** (`prop_4_9`): the two halves of Theorem 4.1.

Checks that are not claims of the paper. Each exhibits explicit functions that satisfy a set of hypotheses at once, so the theorems using that set are not empty: `tension_hypotheses_consistent` (Section 4 and Remark 1.4), `lowT_hypotheses_consistent` (Theorem 1.2), `rounded_hypotheses_consistent` (`thm_1_2_rounded`), `deep_hypotheses_consistent` (`thm_1_2_deep`), `heat_hypotheses_consistent` (Theorem 2.1 (i)–(iii), with the inputs of both sides).

## What is taken as given

- **The critical three-dimensional Ising conformal field theory and the disordered-side exponents** (T. C. Huang, *Construction of the three-dimensional Ising conformal field theory*, hexagonmath.org/2612.02399; C.-M. Chang, R. Liu, W.-J. Ma and F. Xu, hexagonmath.org/2612.03251; D. Goel, *Thermal critical exponents and hyperscaling proved for 3D Ising magnets*, hexagonmath.org/2612.03280, Theorem 1.1 and (1.3)–(1.4)): the bounds `1/2 < Δ < 3/4` and `2Δ < E < 2.71` (`CriticalDims`); `A_r = r^(−2Δ + o(1))` (`CriticalAverageDecay`); `ξ(β_c − t) = t^(−ν + o(1))` (`DisorderedCorrelationLength`).
- **The ordered-side magnetization** (D. Goel, *The spontaneous magnetization of the 3D Ising model vanishes with exponent Δ/(3 − E)*, doi:10.5281/zenodo.25367927, Theorem 1.1(i)): `M(β_c + t) = t^(νΔ + o(1))` (`MagnetizationExponent`).
- **The mean-field bound** (H. Duminil-Copin and V. Tassion, Commun. Math. Phys. 343 (2016), Theorem 2.1(1)): `M(β_c + t) ≥ c t^(1/2)` (`MeanFieldLower`).
- **The surface-tension derivative** (M. Aizenman, *Geometric analysis of Ising models, Part III*, arXiv:2509.02850, Theorem 8.2, (8.8)): `dτ/dβ ≥ 2M²` in the weak sense. Lean takes the integrated form `τ(β₂) − τ(β₁) ≥ ∫_{β₁}^{β₂} 2M²` for `β_c < β₁ ≤ β₂` (`TensionDerivLower`), which follows from the weak form with the monotonicity of `τ` and an approximation of the endpoints from inside.
- **Standard properties of the Ising model**: Griffiths' second inequality (monotonicity and positivity of `M` above `β_c`, nonnegativity of the bond covariances); `τ ≥ 0`; every covariance of two bond variables is at most one.
- **The paper's Ising-model estimates**, which use the constructions above and are not formalized: display (2.1), the pointwise majorant leading to display (2.2), and display (2.3); Lemma 2.4 and Proposition 2.5; the display in the proof of Proposition 2.7; Lemma 3.1; the axial moment representation and the window bounds in the proof of Proposition 3.2; the box, tail and FKG–Lipschitz bounds in the proof of Lemma 3.3; Proposition 3.8; Proposition 3.29, or, in `prop_3_29_bridge` and `thm_1_2_deep`, Lemma 3.28 on the axis and the pinning and coupling-lowering bound of its proof; the estimate of Proposition 4.5; the integrated column bound in the proof of Proposition 4.9.

## Not formalized

Lemma 2.4, Proposition 2.5, Lemma 2.6, Lemma 3.1, the crossover and variance assertions of Proposition 3.2, Corollary 3.4, Lemma 3.5, Proposition 3.6, Theorem 3.7, Proposition 3.8, Lemmas 3.9–3.28, Proposition 3.27, Proposition 3.29 except its last step (proved as `prop_3_29_bridge`), Lemmas 4.3, 4.4, 4.6 and 4.7, Proposition 4.8, and Appendix A. These rest on the Ising model, random currents and reflection positivity, which are not in Lean's library. CLAIM_MAP.tsv lists them.

## Other routes

- Theorem 1.2: the susceptibility bound outside a box uses a summable comparison of `n² T_β(n e₁)` with an inverse square, which gives a bounded outer contribution; this suffices for the exponent.
- Theorem 2.1(i): the far tail is bounded by a constant (from `e^y ≥ y^k/k!` and an inverse square) rather than by the full exponential bound (2.2), which suffices for the exponent; the lower bound for the energy deficit integrates the lower envelope over `(0, t)` rather than over `[t/2, t]`.
- Theorem 2.1(ii): each range of the shell sum is bounded by a power of `t` times one fixed summable weight, in place of the integral comparison of the printed proof; the lower bound uses the shells between `x/2` and `x`, `x = t^(−ν + η)`.
- Theorem 2.1(ii) and Lemma 3.3: Lean proves the ordered side from any upper bound `ξ'(β_c + t) ≤ t^(−ν − o(1))` (`thm_2_1_ii_of`) and supplies it from Theorem 3.30.

## Comparing the statements

[../comparator/Challenge.lean](../comparator/Challenge.lean) repeats the statements of `Paper/Statements.lean` with their proofs left open. See [../comparator/README.md](../comparator/README.md).

## How this release was checked

We built the project from a clean checkout with Lean 4.35.0 and the pinned Mathlib release. For all 25 theorems, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`.

`leanchecker` replayed the compiled library. All seven checker runs on the full declaration export passed with no type errors, using Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron, the bundled NanoDa and NanoDa 0.4.32. Both NanoDa runs could not print their own axiom listing; the axioms are those reported by Lean above.

`lake comparator` accepted every compared theorem in its standard mode and with `--paranoid`, with NanoDa 0.4.32.
