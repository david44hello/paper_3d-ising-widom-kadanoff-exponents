-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Defs.Prop38
public import IsingScalingLaws.Proofs.LowT
public import IsingScalingLaws.Proofs.PowerTools
public import Mathlib.Tactic.FunProp

/-! # From the two rounded scales to the conditional bound

The loss parameter in the rounded bound is chosen to be half the
permitted loss. The first strict margin of the prediction argument
leaves room for the subpower factors. The converse at the end is
only for transferring consistency examples.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

/-- Compute the power of the complete right-hand side at fixed parameters. -/
theorem rounded_scale_exponent {βc Δ E : ℝ} {M : ℝ → ℝ} {A : ℕ → ℝ}
    (hA : CriticalAverageDecay A Δ) (hM : MagnetizationExponent M βc Δ E)
    {C α κ : ℝ} (hc : 0 < C) (hα : α < nu E) (hκ : κ < 1 / 10) (b : ℝ) :
    LogExp (fun t =>
      let r := windowRadius E α t
      let l := ⌊(r : ℝ) ^ (1 - 2 * κ)⌋₊
      C * (r : ℝ) * t ^ (-b) * Real.sqrt (A l) / M (βc + t))
      (-nu E - b + α - Δ * (α + 2 * κ * (nu E - α))) := by
  have hr := logExp_window hα
  have hi : (-nu E + α) * (1 - 2 * κ) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hl := (hr.rpow (1 - 2 * κ)).floor hi
  have hs := (PowerDecay.comp hA hl hi).rpow (1 / 2)
  simp only [← Real.sqrt_eq_rpow] at hs
  have he := ((((LogExp.const hc).mul hr).mul (LogExp.id.rpow (-b))).mul hs).div hM
  convert he using 1
  unfold betaMag
  ring

theorem prop_3_8_bridge_proof {βc Δ E : ℝ} {ξp M : ℝ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hM : MagnetizationExponent M βc Δ E)
    (hround : RoundedCorrelationUpper ξp M A βc Δ E) :
    ConditionalCorrelationUpper ξp M βc E := by
  intro b hb
  obtain ⟨a, ha, α, hα, κ, hκ, hmargin, C, hc, hu⟩ := hround (b / 2) (by linarith)
  have hn : 0 < nu E := div_pos one_pos (by linarith [hdims.2.2.2])
  have he := rounded_scale_exponent hA hM hc (show α < nu E by linarith [hα.2]) hκ.2 (b / 2)
  let z := -nu E - b / 2 + α - Δ * (α + 2 * κ * (nu E - α))
  have hgap : -nu E - b < z := by unfold z; linarith [hα.1]
  have hbound := he.2 (z - (-nu E - b)) (sub_pos.mpr hgap)
  simp only [z, sub_sub_cancel] at hbound
  refine ⟨a, ha, 1, one_pos, ?_⟩
  filter_upwards [hu, hbound] with t ht hpow
  intro hreg
  rw [one_mul]
  exact (ht hreg).trans hpow

/-- The converse can be used to equip abstract examples with the
rounded bound. It is independent of the forward deduction. -/
theorem rounded_of_conditional {βc Δ E : ℝ} {ξp M : ℝ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hM : MagnetizationExponent M βc Δ E)
    (hcond : ConditionalCorrelationUpper ξp M βc E) :
    RoundedCorrelationUpper ξp M A βc Δ E := by
  intro b hb
  have hn : 0 < nu E := div_pos one_pos (by linarith [hdims.2.2.2])
  have hΔ : 0 < Δ := by linarith [hdims.1]
  let loss := fun x => Δ * (x + 2 * x * (nu E - x))
  have hlim : Tendsto loss (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto loss (𝓝[>] 0) (𝓝 (loss 0)) :=
      (show Continuous loss by unfold loss; fun_prop).continuousWithinAt
    simpa [loss] using h
  have hmin : 0 < min (nu E / 2) (min (1 / 10 : ℝ) (b / 2)) :=
    lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  obtain ⟨x, hx, hx', hxloss⟩ := (small_pos.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hmin)).and
      (hlim.eventually_lt_const hb))).exists
  obtain ⟨hxn, hxκ, hxb⟩ := (show x < nu E / 2 ∧ x < 1 / 10 ∧ x < b / 2 by simpa using hx')
  have hxν : x < nu E := by linarith
  have hl : 0 < loss x := mul_pos hΔ
    (add_pos hx (mul_pos (by positivity) (sub_pos.mpr hxν)))
  obtain ⟨a, ha, C, hc, hu⟩ := hcond (b / 2) (by linarith)
  refine ⟨a, ha, x, ⟨hx, hxn⟩, x, ⟨hx, hxκ⟩, hxloss, 1, one_pos, ?_⟩
  have he := rounded_scale_exponent hA hM one_pos hxν hxκ b
  let z := -nu E - b + x - loss x
  have gap : z < -nu E - b / 2 := by unfold z; linarith
  let d := (-nu E - b / 2 - z) / 2
  have hd : 0 < d := by unfold d; linarith
  have hleft := ((LogExp.const hc).mul (LogExp.id.rpow (-nu E - b / 2))).2 d hd
  rw [zero_add, one_mul, show -nu E - b / 2 - d = z + d by unfold d; ring] at hleft
  filter_upwards [hu, hleft, he.1 d hd] with t ht hupper hlower
  intro r l hreg
  exact ((ht hreg).trans hupper).trans hlower

theorem thm_1_2_rounded_proof {βc Δ E : ℝ} {ξp χp M : ℝ → ℝ} {T χT : ℝ → ℕ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ) (hMb : MagnetizationBasic M βc)
    (hM : MagnetizationExponent M βc Δ E)
    (hax : AxialMoment T ξp βc) (hwin : WindowAxialLower T A βc E)
    (hχ : WindowSusceptibilityLower χp A βc E) (hround : RoundedCorrelationUpper ξp M A βc Δ E)
    (hreg : MagnetizationRegular M βc) (hir : InfraredBound χT βc)
    (hbox : WindowBoxUpper χT A βc E) (htail : SusceptibilityTail χp χT T βc) :
    LogExp (fun t => ξp (βc + t)) (-nu E) ∧ LogExp (fun t => χp (βc + t)) (-gammaExp Δ E) := by
  exact thm_1_2_proof hdims hA hMb hax hwin hχ
    (prop_3_8_bridge_proof hdims hA hM hround) hreg hir hbox htail

/-- Transfer the same witnesses without changing any of the functions. -/
theorem rounded_hypotheses_consistent_of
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
        MagnetizationRegular M βc ∧ InfraredBound χT βc ∧ WindowBoxUpper χT A βc E ∧
        SusceptibilityTail χp χT T βc := by
  obtain ⟨βc, Δ, E, ξp, χp, M, T, χT, A, hdims, hA, hMb, hM, hax, hwin, hχ, hcond, hrest⟩ := h
  exact ⟨βc, Δ, E, ξp, χp, M, T, χT, A, hdims, hA, hMb, hM, hax, hwin, hχ,
    rounded_of_conditional hdims hA hM hcond, hrest⟩

end IsingScalingLaws
