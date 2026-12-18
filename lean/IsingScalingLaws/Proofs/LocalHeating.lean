-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Defs.LocalHeating
public import IsingScalingLaws.Proofs.PowerTools
public import Mathlib.Tactic.FieldSimp

/-! # Magnetization regularity from polynomial decay and local heating

We compare the rounded boundary radius with two powers of the shifted
temperature and use decay only on that polynomial range. After division
by magnetization, both interpolation costs have positive exponents.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

theorem heating_order {f g : ℝ → ℝ} {p q : ℝ} (hf : LogExp f p) (hg : LogExp g q)
    (hpq : q < p) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t := by
  have hd : 0 < (p - q) / 2 := by linarith
  have hu := hf.2 _ hd
  rw [show p - (p - q) / 2 = q + (p - q) / 2 by ring] at hu
  filter_upwards [hu, hg.1 _ hd] with t hf' hg' using hf'.trans hg'

theorem heating_zero {f : ℝ → ℝ} {p : ℝ} (hf : LogExp f p) (hp : 0 < p) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hi := (LogExp.const one_pos).div hf
  simpa only [Pi.inv_def, one_div, inv_inv] using
    (hi.tendsto_atTop (by linarith)).inv_tendsto_atTop

theorem heating_shift {a : ℝ} (ha : 0 < a) :
    LogExp (fun t => t - t ^ (1 + a)) 1 := by
  have hh := LogExp.id.div (LogExp.const (show (0:ℝ) < 2 by norm_num))
  rw [sub_zero] at hh
  have he := heating_order (LogExp.id.rpow (1 + a)) hh (by linarith)
  constructor
  · apply hh.1.of_eventually_le
    filter_upwards [he] with t ht
    linarith
  · apply LogExp.id.2.of_eventually_le
    filter_upwards [small_pos] with t ht using sub_le_self _ (Real.rpow_pos_of_pos ht _).le

theorem heating_ceil {p : ℝ} (hp : p < 0) :
    LogExp (fun t => (⌈t ^ p⌉₊ : ℝ)) p := by
  have he : LogExp (fun t => t ^ p) p := by
    simpa only [one_mul] using LogExp.id.rpow p
  have hu := (LogExp.const (show (0:ℝ) < 2 by norm_num)).mul he
  rw [zero_add] at hu
  refine ⟨he.1.of_eventually_le (Eventually.of_forall fun t => Nat.le_ceil _),
    hu.2.of_eventually_le ?_⟩
  filter_upwards [(he.tendsto_atTop hp).eventually (eventually_ge_atTop 1)] with t ht
  linarith [Nat.ceil_lt_add_one (show 0 ≤ t ^ p by linarith)]

/-- Polynomial-distance decay applies at the shifted temperature u,
even though the boundary radius B was defined using t. -/
theorem heating_pins {T : ℝ → ℕ → ℝ} {βc E a : ℝ}
    (hpoly : PolynomialAxial T βc E) (hν : 0 < nu E) (ha : 0 < a)
    {q : ℝ} (hq : 0 < q) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      T (βc + (t - t ^ (1 + a))) ⌈t ^ (-nu E - a / 5)⌉₊ ≤ (t - t ^ (1 + a)) ^ q := by
  have hu := heating_shift ha
  have hconv := tendsto_nhdsWithin_iff.mpr ⟨heating_zero hu one_pos, hu.pos⟩
  have hB := heating_ceil (show -nu E - a / 5 < 0 by linarith)
  have hlo := heating_order (hu.rpow (-nu E - a / 6)) hB (by linarith)
  have hhi := heating_order hB (hu.rpow (-(nu E + a / 4))) (by linarith)
  have hb := hpoly (a / 6) (by linarith) (nu E + a / 4) (by linarith) q hq
  filter_upwards [hconv.eventually hb, hlo, hhi] with t h ht₁ ht₂ using h _ ht₁ ht₂

theorem heating_cost_margin {a α ε E Δ : ℝ} (hdims : CriticalDims Δ E)
    (hα : 0 < α) (hαδ : α < a / (5 * (E + Δ + nu E)))
    (hε : 0 < ε) (hεδ : ε < a / (5 * (E + Δ + nu E))) :
    0 < 2 * a / 5 - α * (E + Δ) - (nu E - α) * ε := by
  have hν : 0 < nu E := div_pos one_pos (by linarith [hdims.2.2.2])
  have hs : 0 < E + Δ := by linarith [hdims.1, hdims.2.2.1]
  have ht : 0 < 5 * (E + Δ + nu E) := by positivity
  have h1 := (lt_div_iff₀ ht).mp hαδ
  have h2 := (lt_div_iff₀ ht).mp hεδ
  linarith [mul_pos hα hν, mul_pos hε hs, mul_pos hα hε]

theorem prop_3_29_bridge_proof {βc Δ E : ℝ} {M : ℝ → ℝ} {A : ℕ → ℝ} {T : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hM : MagnetizationExponent M βc Δ E) (hMb : MagnetizationBasic M βc)
    (hpoly : PolynomialAxial T βc E) (hheat : LocalHeatingBound M T A βc E) :
    MagnetizationRegular M βc := by
  intro a ha
  have hν : 0 < nu E := div_pos one_pos (by linarith [hdims.2.2.2])
  have hΔ : 0 < Δ := by linarith [hdims.1]
  have hE : 0 < E := by linarith [hdims.2.2.1]
  have hid : nu E * (3 - E) = 1 := div_mul_cancel₀ _ (by linarith [hdims.2.2.2])
  let δ := a / (5 * (E + Δ + nu E))
  obtain ⟨α, ⟨ha₀, ha'⟩, ε, ⟨he₀, he'⟩, C, hc, hlocal⟩ := hheat a ha δ (by unfold δ; positivity)
  obtain ⟨hαδ, hαν⟩ := lt_min_iff.mp ha'
  have hcost := heating_cost_margin hdims ha₀ hαδ he₀ he'
  let q := 1 + 2 * (nu E + a / 5) + betaMag Δ E
  have hq : 0 < q := by unfold q betaMag; positivity
  have hpins := heating_pins hpoly hν ha hq
  have hu := heating_shift ha
  have hB := heating_ceil (show -nu E - a / 5 < 0 by linarith)
  have hr := logExp_window (show α < nu E by linarith)
  have hs := (PowerDecay.comp hA hr (by linarith)).rpow (1 / 2)
  simp only [← Real.sqrt_eq_rpow] at hs
  have hbase := (LogExp.const hc).mul (LogExp.id.rpow (1 + a))
  have hpin := (((LogExp.const (show (0:ℝ) < 26 by norm_num)).mul
    (hB.pow 2)).mul (hu.rpow q)).div hM
  have hin := (hbase.mul ((hr.rpow (3 - E + ε)).mul hs)).div hM
  have hout := (hbase.mul (((hB.pow 3).mul (hr.rpow (-E + ε))).mul hs)).div hM
  have hl₁ := heating_zero hpin (by unfold q; push_cast; linarith)
  have hl₂ := heating_zero hin (by unfold betaMag; linarith)
  have hl₃ := heating_zero hout (by unfold betaMag; push_cast; linarith)
  have hcon := (hl₁.add (hl₂.add hl₃)).const_sub 1
  rw [add_zero, add_zero, sub_zero] at hcon
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcon tendsto_const_nhds ?_ ?_
  · filter_upwards [small_pos, hlocal, hpins] with t ht hloc hT
    have hm := hMb.2 (βc + t) (by linarith)
    have hpin' := mul_le_mul_of_nonneg_left hT
      (by positivity : 0 ≤ 26 * (⌈t ^ (-nu E - a / 5)⌉₊ : ℝ) ^ 2)
    rw [← add_div, ← add_div, sub_le_iff_le_add, ← add_div, one_le_div hm]
    dsimp only at hloc
    linarith
  · filter_upwards [small_pos, hu.pos] with t ht hu'
    have hm := hMb.2 (βc + t) (by linarith)
    rw [div_le_one hm]
    apply hMb.1 (show βc < βc + (t - t ^ (1 + a)) by linarith) (show βc < βc + t by linarith)
    exact add_le_add_right (sub_le_self _ (Real.rpow_pos_of_pos ht _).le) _

end IsingScalingLaws
