-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Proofs.PowerTools
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

/-! # Surface tension and dimension constraints

We compute powers at the actual rounded scales. The lower bound is taken
along the diagonal of the two small loss parameters. For the consistency
bound we integrate on the upper half of the temperature interval.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

theorem tension_nu_pos {Δ E : ℝ} (h : CriticalDims Δ E) : 0 < nu E :=
  div_pos one_pos (by linarith [h.2.2.2])

theorem tension_half {M : ℝ → ℝ} {βc Δ E : ℝ} (hM : MagnetizationExponent M βc Δ E) :
    LogExp (fun t => M (βc + t / 2)) (betaMag Δ E) := by
  have he : LogExp (fun t => t / 2) 1 := by
    simpa only [sub_zero] using LogExp.id.div (LogExp.const (show (0:ℝ) < 2 by norm_num))
  have ht : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, he.pos⟩
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      ((continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)))
  simpa only [mul_one] using LogExp.comp hM he ht

theorem rem_1_4_E_le_three_sub_two_delta_proof {βc Δ E : ℝ} {M : ℝ → ℝ}
    (hdims : CriticalDims Δ E) (hM : MagnetizationExponent M βc Δ E)
    (hmf : MeanFieldLower M βc) :
    E ≤ 3 - 2 * Δ ∧ E < 2 := by
  obtain ⟨c, hc, h⟩ := hmf
  have hpow := (LogExp.const hc).mul (LogExp.id.rpow (1 / 2))
  have hle := LogUpper.le_of_lower hM.2 (hpow.1.of_eventually_le h)
  have hd : 0 < 3 - E := by linarith [hdims.2.2.2]
  unfold betaMag nu at hle
  field_simp at hle
  constructor <;> linarith [hdims.1]

theorem prop_4_5_proof {βc Δ E : ℝ} {τ : ℝ → ℝ} (hdims : CriticalDims Δ E)
    (hup : TensionPatchUpper τ βc E) :
    LogUpper (fun t => τ (βc + t)) (2 * nu E) := by
  intro ε hε
  have hn := tension_nu_pos hdims
  let a := min (nu E / 4) (ε / 4)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have ha' : a ≤ nu E / 4 := min_le_left _ _
  have ha'' : a ≤ ε / 4 := min_le_right _ _
  obtain ⟨C, hC, hu⟩ := hup a ⟨ha, by linarith⟩
  have he := (LogExp.const hC).div ((logExp_window (show a < nu E by linarith)).pow 2)
  have hbound := he.2.of_eventually_le (g := fun t => τ (βc + t)) hu
  apply hbound (0 - (-nu E + a) * (↑(2 : ℕ) : ℝ) - (2 * nu E - ε)) (by push_cast; linarith)
    |>.mono
  intro t htt
  convert htt using 2
  ring

theorem prop_4_9_proof {βc Δ E : ℝ} {τ M : ℝ → ℝ} {A : ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hA : CriticalAverageDecay A Δ) (hM : MagnetizationExponent M βc Δ E)
    (hMb : MagnetizationBasic M βc) (hlow : TensionColumnLower τ M A βc E) :
    LogLower (fun t => τ (βc + t)) (2 * nu E) := by
  have hn := tension_nu_pos hdims
  have hMhalf := tension_half hM
  let θ : ℝ → ℝ := fun x =>
    1 + (-nu E + x) * (1 - 3 * x) + betaMag Δ E * 2 -
      ((-nu E + x) * (-(2 * Δ)) + (-nu E + x) * (E + x))
  have h0 : θ 0 = 2 * nu E := by
    have hd : 0 < 3 - E := by linarith [hdims.2.2.2]
    unfold θ betaMag nu
    field_simp
    ring
  have ht : Tendsto θ (𝓝[>] 0) (𝓝 (2 * nu E)) := by
    rw [← h0]
    exact (show Continuous θ by unfold θ; fun_prop).continuousWithinAt
  intro ε hε
  obtain ⟨x, hx, hx1, hx2, hx3⟩ := (small_pos.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show 0 < nu E / 4 by linarith))).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 / 10 by norm_num))).and
        (ht.eventually_lt_const (show 2 * nu E < 2 * nu E + ε by linarith))))).exists
  obtain ⟨c, hc, hb⟩ := hlow x ⟨hx, hx1⟩ x ⟨hx, hx2⟩
  have hr := logExp_window (show x < nu E by linarith)
  have hs := (hr.rpow (1 - 3 * x)).floor
    (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  have hA' := PowerDecay.comp hA hr (by linarith)
  have hnumer := (((LogExp.const hc).mul LogExp.id).mul hs).mul (hMhalf.pow 2)
  have hdenom := hA'.mul (hr.rpow (E + x))
  have hl : LogLower (fun t => τ (βc + t)) (θ x) := by
    have hl' := (hnumer.div hdenom).1.of_eventually_le (g := fun t => τ (βc + t)) hb
    simpa only [θ, zero_add, Nat.cast_ofNat] using hl'
  simpa only [add_sub_cancel] using hl (2 * nu E + ε - θ x) (sub_pos.mpr hx3)

theorem thm_4_1_proof {βc Δ E : ℝ} {τ M : ℝ → ℝ} {A : ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hA : CriticalAverageDecay A Δ) (hM : MagnetizationExponent M βc Δ E)
    (hMb : MagnetizationBasic M βc) (hup : TensionPatchUpper τ βc E)
    (hlow : TensionColumnLower τ M A βc E) :
    LogExp (fun t => τ (βc + t)) (2 * nu E) := by
  exact ⟨prop_4_9_proof hdims hA hM hMb hlow, prop_4_5_proof hdims hup⟩

theorem rem_4_2_proof {βc Δ E : ℝ} {τ M : ℝ → ℝ} (hdims : CriticalDims Δ E)
    (hM : MagnetizationExponent M βc Δ E) (hMb : MagnetizationBasic M βc)
    (hτ0 : TensionNonneg τ βc) (hderiv : TensionDerivLower τ M βc)
    (hup : TensionPatchUpper τ βc E) :
    LogLower (fun t => τ (βc + t)) (1 + 2 * betaMag Δ E) ∧ E ≤ 1 + 2 * Δ := by
  have hl : LogLower (fun t => τ (βc + t)) (1 + 2 * betaMag Δ E) := by
    have he := LogExp.id.mul ((tension_half hM).pow 2)
    rw [Nat.cast_ofNat, mul_comm (betaMag Δ E) 2] at he
    apply he.1.of_eventually_le
    filter_upwards [small_pos] with t ht
    have ha : βc < βc + t / 2 := by linarith
    have hab : βc + t / 2 ≤ βc + t := by linarith
    let F := fun β => 2 * M β ^ 2
    have hmono : MonotoneOn F (Set.Icc (βc + t / 2) (βc + t)) := by
      intro x hx y hy hxy
      have hx' : βc < x := ha.trans_le hx.1
      have hy' : βc < y := hx'.trans_le hxy
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hMb.2 _ hx').le (hMb.1 hx' hy' hxy) 2) (by norm_num)
    have hi : IntervalIntegrable F MeasureTheory.volume (βc + t / 2) (βc + t) :=
      MonotoneOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])
    have hi' := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (c := F (βc + t / 2))) hi
      (fun x hx => hmono ⟨le_rfl, hab⟩ hx hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi'
    have hi'' := (hi'.trans (hderiv _ _ ha hab)).trans
      (sub_le_self _ (hτ0 _ ha))
    convert hi'' using 1
    unfold F
    ring
  refine ⟨hl, ?_⟩
  have hle := (prop_4_5_proof hdims hup).le_of_lower hl
  have hd : 0 < 3 - E := by linarith [hdims.2.2.2]
  unfold betaMag nu at hle
  field_simp at hle
  linarith

end IsingScalingLaws
