-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Defs.Hypotheses
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Scaling identities after substitution of the critical exponents

At the energy dimension 3/2 the positive part vanishes but all
three thermal identities still hold. Beyond it they become strict.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

theorem cor_1_3_a_proof {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    gammaExp Δ E = (2 - etaExp Δ) * nu E ∧
      gammaExp Δ E = betaMag Δ E * (deltaIso Δ - 1) ∧
      2 * betaMag Δ E + gammaExp Δ E = 3 * nu E ∧
      3 * (deltaIso Δ - 1) / (deltaIso Δ + 1) = 2 - etaExp Δ := by
  have hΔ : 0 < Δ := by linarith [hdims.1]
  unfold gammaExp etaExp betaMag deltaIso
  refine ⟨by ring, ?_, by ring, ?_⟩
  · field_simp
    ring
  · rw [show (3 - Δ) / Δ + 1 = 3 / Δ by field_simp; ring]
    field_simp
    ring

theorem cor_1_3_b_proof {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    (E ≤ 3 / 2 →
      alphaExp E = 2 - 3 * nu E ∧ 0 ≤ alphaExp E ∧
        alphaExp E + 2 * betaMag Δ E + gammaExp Δ E = 2 ∧
        alphaExp E + betaMag Δ E * (1 + deltaIso Δ) = 2 ∧
        3 * nu E = 2 - alphaExp E) ∧
    (3 / 2 < E →
      alphaExp E = 0 ∧
        2 < alphaExp E + 2 * betaMag Δ E + gammaExp Δ E ∧
        2 < alphaExp E + betaMag Δ E * (1 + deltaIso Δ) ∧
        2 - alphaExp E < 3 * nu E) := by
  have hΔ : 0 < Δ := by linarith [hdims.1]
  have hd : 0 < 3 - E := by linarith [hdims.2.2.2]
  have hsum := (cor_1_3_a_proof hdims).2.2.1
  have hprod : betaMag Δ E * (1 + deltaIso Δ) = 3 * nu E := by
    unfold betaMag deltaIso
    field_simp
    ring
  constructor
  · intro hE
    have hn : 0 ≤ 2 - 3 * nu E := by
      unfold nu
      field_simp
      linarith
    have ha : alphaExp E = 2 - 3 * nu E := max_eq_left hn
    exact ⟨ha, ha.symm ▸ hn, by linarith, by linarith, by linarith⟩
  · intro hE
    have hn : 2 - 3 * nu E < 0 := by
      unfold nu
      field_simp
      linarith
    have ha : alphaExp E = 0 := max_eq_right hn.le
    exact ⟨ha, by linarith, by linarith, by linarith⟩

end IsingScalingLaws
