-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Proofs.PowerTools

/-! # Uniform two-bond estimates

Slightly enlarging the window absorbs its fixed prefactor and rounding.
One common distance threshold then absorbs the two amplitude constants
for every pair, above and below the critical point.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

theorem pair_absorb {a b c d : ℝ} (hab : a < b) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ d * (n : ℝ) ^ b := by
  have hm := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hm.eventually (eventually_ge_atTop (c / d)),
      eventually_gt_atTop (0 : ℕ)] with n h hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : c ≤ (n : ℝ) ^ (b - a) * d := (div_le_iff₀ hd).mp h
  calc
    _ ≤ (n : ℝ) ^ (b - a) * d * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos hn' _).le
    _ = _ := by rw [mul_comm _ d, mul_assoc, ← Real.rpow_add hn', sub_add_cancel]

theorem thm_2_1_iii_proof {βc Δ E : ℝ} {ι : Type*} {dist : ι → ℕ} {Cov : ℝ → ι → ℝ}
    (hdims : CriticalDims Δ E) (hlaw : WindowPairLaw dist Cov βc E) :
    ∀ κ > 0, ∀ ε > 0, ∃ n₀ : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : ι, n₀ ≤ dist i →
      (dist i : ℝ) ≤ t ^ (-nu E + κ) →
        ((dist i : ℝ) ^ (-2 * E - ε) ≤ Cov (βc - t) i ∧
          Cov (βc - t) i ≤ (dist i : ℝ) ^ (-2 * E + ε)) ∧
        ((dist i : ℝ) ^ (-2 * E - ε) ≤ Cov (βc + t) i ∧
          Cov (βc + t) i ≤ (dist i : ℝ) ^ (-2 * E + ε)) := by
  intro κ hκ ε hε
  have hν : 0 < nu E := div_pos one_pos (by linarith [hdims.2.2.2])
  let δ := min (κ / 2) (nu E / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδν : δ < nu E := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδκ : δ < κ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨N, c, hc, C, _, d, hd, hw⟩ := hlaw δ ⟨hδ, hδν⟩ (ε/4) (by linarith)
  have hl := pair_absorb (c := 1)
    (show -2 * E - ε < -2 * E - ε/4 by linarith) hc
  have hu := pair_absorb (c := C)
    (show -2 * E + 2 * (ε/4) < -2 * E + ε by linarith) (show (0:ℝ) < 1 by norm_num)
  simp only [one_mul] at hl hu
  obtain ⟨n₀, hk⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and (hl.and hu))
  have hr := ((LogExp.const hd).mul (logExp_window hδν)).1 (κ - δ) (sub_pos.mpr hδκ)
  rw [show 0 + (-nu E + δ) + (κ - δ) = -nu E + κ by ring] at hr
  refine ⟨n₀, ?_⟩
  filter_upwards [hw, hr] with t hwin hrad
  intro i hi hin
  obtain ⟨hN, hlow, hupp⟩ := hk (dist i) hi
  obtain ⟨⟨hl₁, hu₁⟩, hl₂, hu₂⟩ := hwin i hN (hin.trans hrad)
  exact ⟨⟨hlow.trans hl₁, hu₁.trans hupp⟩, hlow.trans hl₂, hu₂.trans hupp⟩

end IsingScalingLaws
