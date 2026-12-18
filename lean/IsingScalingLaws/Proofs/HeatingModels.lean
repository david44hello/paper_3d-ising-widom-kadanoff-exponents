-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Proofs.LocalHeating
public import IsingScalingLaws.Proofs.Prop38

/-! # Consistency of the local heating estimates

This construction is for abstract examples only. Starting with a model
of the rounded-scale hypotheses we keep its axial kernel and replace the
magnetization by an exact power. The upper length law is used here only
to test the hypotheses on the example, never in the proof of regularity.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

theorem heating_example_axial {βc E : ℝ} {ξp : ℝ → ℝ} {T : ℝ → ℕ → ℝ}
    (hx : AxialMoment T ξp βc) (hu : LogUpper (fun t => ξp (βc + t)) (-nu E)) :
    PolynomialAxial T βc E := by
  intro ε hε D _ q _
  filter_upwards [small_pos, hu (ε / 2) (by linarith),
    low_log_negligible (show -ε / 2 < 0 by linarith) 0 (-q)] with t ht hu' hl
  intro n hn _
  obtain ⟨hpos, h₀, hpair⟩ := hx (βc+t) (by linarith)
  have hle : t ^ (-ε / 2) ≤ (n : ℝ) / ξp (βc + t) := by
    apply (le_div_iff₀ hpos).2
    refine (mul_le_mul_of_nonneg_left hu' (Real.rpow_pos_of_pos ht _).le).trans ?_
    rw [← Real.rpow_add ht, show -ε / 2 + (-nu E - ε / 2) = -nu E - ε by ring]
    exact hn
  refine ((hpair n).2.trans (mul_le_of_le_one_left (Real.exp_pos _).le h₀)).trans ?_
  rw [← Real.log_le_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos ht _),
      Real.log_exp, Real.log_rpow ht, neg_div]
  linarith

/-- Exact powers with exponent at most three change by at most
three times the relative shift times the original value. -/
theorem heating_power_difference {a p t : ℝ} (ht : 0 < t)
    (hu : 0 < t - t ^ (1 + a)) (hp : p ≤ 3) :
    t ^ p - (t - t ^ (1 + a)) ^ p ≤ 3 * t ^ (p + a) := by
  rw [Real.rpow_add ht, Real.rpow_one] at hu
  have hx := Real.rpow_pos_of_pos ht a
  have h : 0 < 1 - t ^ a := pos_of_mul_pos_right (by linarith : 0 < t * (1 - t ^ a)) ht.le
  have hle := Real.rpow_le_rpow_of_exponent_ge h (by linarith) hp
  have h3 : (1 - t ^ a) ^ (3:ℝ) = (1 - t ^ a) ^ (3:ℕ) := by
    exact_mod_cast Real.rpow_natCast (1 - t ^ a) 3
  rw [h3] at hle
  have hpow : 1 - 3 * t ^ a ≤ (1 - t ^ a) ^ p := by
    apply le_trans _ hle
    linarith [mul_nonneg (sq_nonneg (t ^ a)) (by linarith : 0 ≤ 3 - t ^ a)]
  rw [Real.rpow_add ht, Real.rpow_one, ← mul_one_sub, Real.mul_rpow ht.le h.le, Real.rpow_add ht]
  linarith [mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos ht p).le]

theorem heating_power_model {βc Δ E : ℝ} {A : ℕ → ℝ} {T : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hT : ∀ β > βc, ∀ n, 0 ≤ T β n) :
    LocalHeatingBound (fun β => (β - βc) ^ betaMag Δ E) T A βc E := by
  intro a ha δ hδ
  have hn := low_nu_pos hdims
  have hΔ : 0 < Δ := by linarith [hdims.1]
  have hE : 0 < E := by linarith [hdims.2.2.1]
  have hp : betaMag Δ E ≤ 3 := by
    have hd : 0 < 3 - E := by linarith [hdims.2.2.2]
    unfold betaMag nu
    field_simp
    linarith [hdims.2.1, hdims.2.2.2]
  have hid : nu E * (3 - E) = 1 := div_mul_cancel₀ _ (by linarith [hdims.2.2.2])
  obtain ⟨α, hα, ha'⟩ := exists_between (lt_min hδ (show 0 < nu E / 2 by linarith))
  have hαν : α < nu E := by linarith [(lt_min_iff.mp ha').2]
  refine ⟨α, ⟨hα, ha'⟩, δ / 2, ⟨by linarith, by linarith⟩, 1, one_pos, ?_⟩
  have hr := logExp_window hαν
  have hB := heating_ceil (show -nu E - a / 5 < 0 by linarith)
  have hs := (PowerDecay.comp hA hr (by linarith)).rpow (1 / 2)
  simp only [← Real.sqrt_eq_rpow] at hs
  have hv := (LogExp.id.rpow (1 + a)).mul
    (((hB.pow 3).mul (hr.rpow (-E + δ / 2))).mul hs)
  have hl := (LogExp.const (show (0:ℝ) < 3 by norm_num)).mul (LogExp.id.rpow (betaMag Δ E + a))
  have hcomp := heating_order hl hv (by
    unfold betaMag
    push_cast
    linarith [mul_pos hα (add_pos hE hΔ), mul_pos (sub_pos.mpr hαν) hδ])
  filter_upwards [small_pos, (heating_shift ha).pos, hcomp] with t ht hu hc
  dsimp only
  rw [add_sub_cancel_left, add_sub_cancel_left, one_mul]
  apply ((heating_power_difference ht hu hp).trans hc).trans
  have ht' := hT (βc + (t - t ^ (1 + a))) (by linarith) ⌈t ^ (-nu E - a / 5)⌉₊
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- Given any original consistency example, replace the magnetization
by a pure power and retain all its other observables. -/
theorem heating_hypotheses_consistent_of
    (h :
    ∃ (βc Δ E : ℝ) (ξp χp M : ℝ → ℝ) (T χT : ℝ → ℕ → ℝ) (A : ℕ → ℝ),
      CriticalDims Δ E ∧ CriticalAverageDecay A Δ ∧ MagnetizationBasic M βc ∧
        MagnetizationExponent M βc Δ E ∧ AxialMoment T ξp βc ∧ WindowAxialLower T A βc E ∧
        WindowSusceptibilityLower χp A βc E ∧ ConditionalCorrelationUpper ξp M βc E ∧
        MagnetizationRegular M βc ∧ InfraredBound χT βc ∧ WindowBoxUpper χT A βc E ∧
        SusceptibilityTail χp χT T βc) :
    ∃ (βc Δ E : ℝ) (ξp χp M : ℝ → ℝ) (T χT : ℝ → ℕ → ℝ) (A : ℕ → ℝ),
      CriticalDims Δ E ∧ CriticalAverageDecay A Δ ∧ MagnetizationBasic M βc ∧
        MagnetizationExponent M βc Δ E ∧ AxialMoment T ξp βc ∧ WindowAxialLower T A βc E ∧
        WindowSusceptibilityLower χp A βc E ∧ RoundedCorrelationUpper ξp M A βc Δ E ∧
        PolynomialAxial T βc E ∧ LocalHeatingBound M T A βc E ∧
        InfraredBound χT βc ∧ WindowBoxUpper χT A βc E ∧
        SusceptibilityTail χp χT T βc := by
  obtain ⟨βc, Δ, E, ξp, χp, M, T, χT, A, hdims, hA, hMb, _, hax, hwin, hχ, hcond, hreg,
    hrest⟩ := h
  let P := fun β => (β - βc) ^ betaMag Δ E
  have hν := low_nu_pos hdims
  have hmag : 0 < betaMag Δ E := mul_pos hν (by linarith [hdims.1])
  have hPb : MagnetizationBasic P βc := by
    constructor
    · intro x hx y _ hxy
      exact Real.rpow_le_rpow (sub_nonneg.mpr (Set.mem_Ioi.mp hx).le)
        (sub_le_sub_right hxy _) hmag.le
    · exact fun β h => Real.rpow_pos_of_pos (sub_pos.mpr h) _
  have hP : MagnetizationExponent P βc Δ E := by
    unfold MagnetizationExponent P
    simpa only [add_sub_cancel_left, one_mul] using LogExp.id.rpow (betaMag Δ E)
  have hξ := thm_3_30_xi_upper_proof hMb hcond hreg
  have hc : ConditionalCorrelationUpper ξp P βc E := by
    intro b hb
    refine ⟨1, one_pos, 1, one_pos, ?_⟩
    filter_upwards [small_pos, hξ b hb] with t ht hu
    intro _
    have hpos := (hax (βc+t) (by linarith)).1
    have hl := Real.log_nonneg (show 1 ≤ 2 + ξp (βc + t) by linarith)
    rw [one_mul]
    exact (div_le_self hpos.le (by linarith)).trans hu
  exact ⟨βc, Δ, E, ξp, χp, P, T, χT, A, hdims, hA, hPb, hP, hax, hwin, hχ,
    rounded_of_conditional hdims hA hP hc, heating_example_axial hax hξ,
    heating_power_model hdims hA (fun β h n => ((hax β h).2.2 n).1), hrest⟩

end IsingScalingLaws
