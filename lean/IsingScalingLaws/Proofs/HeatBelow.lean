-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Defs.Basic
public import IsingScalingLaws.Defs.Hypotheses
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The specific heat below the critical point

This file proves the disordered-side statement on the specific heat: from the shell decomposition
`C(β_c - t) = 3 ∑ₙ K(β_c - t, n)` and the shell estimates, `C(β_c - t) = t ^ (-α + o(1))`, the energy
deficit `u(β_c) - u(β_c - t) = t ^ (1 - α + o(1))`, and `C(β_c - t)` stays between two positive
constants when `E > 3/2`.

The upper bound splits the shell sum into the first few shells (each bounded by a constant), the
window shells (power law), the middle shells (a uniform bound) and the far shells (exponential
decay, which beats every power). The lower bound keeps the diagonal shell, and when `E < 3/2` the
window shells. The energy bounds integrate the bounds on `C`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingScalingLaws

/-! ## Elementary facts about the exponents -/

theorem h1_E_gt_one {Δ E : ℝ} (h : CriticalDims Δ E) : 1 < E := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  linarith

theorem h1_E_lt_three {Δ E : ℝ} (h : CriticalDims Δ E) : E < 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  linarith

theorem h1_nu_pos {Δ E : ℝ} (h : CriticalDims Δ E) : 0 < nu E := by
  have h3 : 0 < 3 - E := by linarith [h1_E_lt_three h]
  unfold nu
  exact div_pos one_pos h3

theorem h1_nu_gt_half {Δ E : ℝ} (h : CriticalDims Δ E) : 1 / 2 < nu E := by
  have h3 : 0 < 3 - E := by linarith [h1_E_lt_three h]
  have h1 := h1_E_gt_one h
  unfold nu
  rw [lt_div_iff₀ h3]
  linarith

/-- `α = ν (3 - 2E)_+`. -/
theorem h1_alpha_eq {Δ E : ℝ} (h : CriticalDims Δ E) :
    alphaExp E = nu E * max (3 - 2 * E) 0 := by
  have h3 : (3 - E) ≠ 0 := by linarith [h1_E_lt_three h]
  have hν : 2 - 3 * nu E = nu E * (3 - 2 * E) := by
    unfold nu
    field_simp
    ring
  rw [alphaExp, hν, mul_max_of_nonneg _ _ (h1_nu_pos h).le, mul_zero]

theorem h1_alpha_nonneg (E : ℝ) : 0 ≤ alphaExp E := le_max_right _ _

theorem h1_alpha_lt_half {Δ E : ℝ} (h : CriticalDims Δ E) : alphaExp E < 1 / 2 := by
  have := h1_nu_gt_half h
  exact max_lt (by linarith) (by norm_num)

/-! ## Eventual inequalities as `t ↓ 0` -/

/-- For `d > 0`, `t ^ d ≤ c` for all small `t > 0`. -/
theorem h1_ev_rpow_le {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ d ≤ c := by
  have hcont : Tendsto (fun t : ℝ => t ^ d) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto
    rw [Real.zero_rpow hd.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact hcont (Iic_mem_nhds hc)

/-- For `d > 0`, `c ≤ t ^ (-d)` for all small `t > 0`. -/
theorem h1_ev_const_le_rpow_neg {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), c ≤ t ^ (-d) := by
  filter_upwards [h1_ev_rpow_le hd (inv_pos.2 hc), self_mem_nhdsWithin] with t ht ht0
  have ht0' : 0 < t := ht0
  rw [Real.rpow_neg ht0'.le]
  have hpos : 0 < t ^ d := Real.rpow_pos_of_pos ht0' d
  rw [le_inv_comm₀ hc hpos]
  exact ht

/-! ## Power sums -/

/-- Concavity of `x ↦ x ^ p` for `0 < p ≤ 1`, at the right end of `[x - 1, x]`. -/
theorem h1_concave_step {p x : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hx : 1 ≤ x) :
    p * x ^ (p - 1) ≤ x ^ p - (x - 1) ^ p := by
  have hx0 : 0 < x := by linarith
  have h1x : 1 / x ≤ 1 := (div_le_one hx0).2 hx
  have hs : -1 ≤ -(1 / x) := by linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hp0.le hp1
  have hnn : 0 ≤ 1 + -(1 / x) := by linarith
  have h1 : (x - 1) ^ p = x ^ p * (1 + -(1 / x)) ^ p := by
    rw [← Real.mul_rpow hx0.le hnn]
    congr 1
    field_simp
    ring
  have h2 : x ^ (p - 1) = x ^ p / x := Real.rpow_sub_one hx0.ne' p
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  rw [h1, h2]
  have h3 : p * (x ^ p / x) = x ^ p - x ^ p * (1 + p * -(1 / x)) := by
    field_simp
    ring
  rw [h3]
  have := mul_le_mul_of_nonneg_left hb hxp.le
  linarith

/-- `∑_{n ≤ L} n ^ (p - 1) ≤ L ^ p / p` for `0 < p < 1`. -/
theorem h1_power_sum_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (L : ℕ) :
    ∑ n ∈ Finset.range (L + 1), (n : ℝ) ^ (p - 1) ≤ (L : ℝ) ^ p / p := by
  induction L with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero]
    rw [Real.zero_rpow (by linarith), Real.zero_rpow hp0.ne', zero_div]
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hL : (1 : ℝ) ≤ (L : ℝ) + 1 := by
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      linarith
    have hstep := h1_concave_step hp0 hp1.le hL
    rw [add_sub_cancel_right] at hstep
    have key : ((L : ℝ) + 1) ^ (p - 1) ≤ (((L : ℝ) + 1) ^ p - (L : ℝ) ^ p) / p := by
      rw [le_div_iff₀ hp0]
      linarith
    have hsplit : (L : ℝ) ^ p / p + (((L : ℝ) + 1) ^ p - (L : ℝ) ^ p) / p =
        ((L : ℝ) + 1) ^ p / p := by ring
    push_cast
    linarith

/-- A sum restricted by a condition that forces `n < L` is at most the sum over `n < L`. -/
theorem h1_sum_ite_le {N L : ℕ} (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hP : ∀ n, P n → n < L) :
    ∑ n ∈ Finset.range N, (if P n then g n else 0) ≤ ∑ n ∈ Finset.range L, g n := by
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_range.2 (hP n hn.2)
  · intro n _ _
    exact hg n

/-! ## The far shells -/

/-- A single far shell: if `ξ ^ k ≤ M ^ (k - 4)` and `x ≥ max M 2`, then
`x² e^{-2(x-1)/ξ} ≤ k! / x²`. -/
theorem h1_far_term {ξ M x : ℝ} {k : ℕ} (hk : 4 ≤ k) (hξ : 0 < ξ) (hM : 0 ≤ M)
    (hξM : ξ ^ k ≤ M ^ (k - 4)) (hMx : M ≤ x) (hx : 2 ≤ x) :
    x ^ 2 * Real.exp (-(2 * (x - 1)) / ξ) ≤ (k.factorial : ℝ) / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hy : 0 ≤ x / ξ := div_nonneg hx0.le hξ.le
  have hexp1 : Real.exp (-(2 * (x - 1)) / ξ) ≤ Real.exp (-(x / ξ)) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by linarith) hξ.le
  have hfac := Real.pow_div_factorial_le_exp (x / ξ) hy k
  have hpos : 0 < (x / ξ) ^ k := pow_pos (div_pos hx0 hξ) k
  have hkpos : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hexp2 : Real.exp (-(x / ξ)) ≤ k.factorial / (x / ξ) ^ k := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos hkpos hpos), inv_div]
    exact hfac
  have hxk : ξ ^ k * x ^ 4 ≤ x ^ k := by
    have : x ^ k = x ^ (k - 4) * x ^ 4 := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hξM.trans (pow_le_pow_left₀ hM hMx _)
  have hxkpos : 0 < x ^ k := pow_pos hx0 k
  calc x ^ 2 * Real.exp (-(2 * (x - 1)) / ξ)
      ≤ x ^ 2 * (k.factorial / (x / ξ) ^ k) :=
        mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by positivity)
    _ = k.factorial * (ξ ^ k * x ^ 4) / (x ^ k * x ^ 2) := by
        rw [div_pow]
        field_simp
    _ ≤ k.factorial * x ^ k / (x ^ k * x ^ 2) := by gcongr
    _ = k.factorial / x ^ 2 := by
        field_simp


/-! ## The upper bound on the shell sum -/

/-- The upper bound on `C(β_c - t)` for fixed `0 < κ < ν`, `ε > 0` and any exponent
`b ≥ 2 - 2E + ε`: a constant (the first shells and the far shells), plus the window shells
`n ≤ t ^ (-ν + κ)` weighted by `n ^ b`, plus the middle shells. -/
theorem h1_upper_core {βc Δ E : ℝ} {C ξ : ℝ → ℝ} {K : ℝ → ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hsum : FluctuationSumBelow C K βc) (htriv : ShellTrivialBound K βc)
    (hwin : WindowShellLaw K βc E) (hmid : MiddleShellBound K βc E)
    (hfar : SwitchingTailBelow K ξ βc) (hξ : DisorderedCorrelationLength ξ βc E)
    {κ ε b : ℝ} (hκ : κ ∈ Set.Ioo 0 (nu E)) (hε : 0 < ε) (hb : 2 - 2 * E + ε ≤ b) :
    ∃ A B D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      C (βc - t) ≤ A + B * ∑ n ∈ Finset.range (⌊t ^ (-nu E + κ)⌋₊ + 1), (n : ℝ) ^ b +
        D * t ^ ((nu E - κ) * (2 * E - 2 * ε) - 3 * (nu E + κ)) := by
  obtain ⟨n₀, cw, hcw, Cw, hCw, hW⟩ := hwin κ hκ ε hε
  obtain ⟨Cm, hCm, hM⟩ := hmid κ hκ ε hε
  obtain ⟨Cf, hCf, hF⟩ := hfar
  have hν := h1_nu_pos hdims
  have hκ0 : 0 < κ := hκ.1
  set ν := nu E with hνdef
  set k : ℕ := ⌈8 * (ν + κ) / κ⌉₊ + 4 with hkdef
  have hk4 : 4 ≤ k := by omega
  have hkκ : 8 * (ν + κ) ≤ (k : ℝ) * κ := by
    have h8 : 8 * (ν + κ) / κ ≤ (k : ℝ) := by
      rw [hkdef]
      push_cast
      have := Nat.le_ceil (8 * (ν + κ) / κ)
      linarith
    rwa [div_le_iff₀ hκ0] at h8
  have hZs : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    push_cast at this
    exact this
  set Z : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 with hZdef
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun m => by positivity)
  set n₁ : ℕ := max n₀ 1 with hn₁def
  have hn₁ : 1 ≤ n₁ := le_max_right _ _
  have hkf : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
  refine ⟨3 * (100 * (n₁ : ℝ) ^ 3 + Cf * k.factorial * Z), 3 * Cw, 3 * (8 * Cm),
    by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [hsum, htriv, hW, hM, hF, hξ.2 (κ / 2) (by linarith), self_mem_nhdsWithin,
    Ioo_mem_nhdsGT zero_lt_one,
    h1_ev_const_le_rpow_neg (d := ν + κ) (c := 2) (by linarith) two_pos]
    with t hs ht hw hm hf hxi ht0 ht1 hM2
  have ht0' : (0 : ℝ) < t := ht0
  obtain ⟨hK0, hKs, hCeq⟩ := hs
  obtain ⟨hξpos, hfar'⟩ := hf
  set R := t ^ (-ν + κ) with hRdef
  set M := t ^ (-(ν + κ)) with hMdef
  set N : ℕ := ⌈M⌉₊ with hNdef
  set e := (ν - κ) * (2 * E - 2 * ε) with hedef
  have hM0 : 0 ≤ M := by linarith
  have hMN : M ≤ (N : ℝ) := Nat.le_ceil M
  have hN2M : (N : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one hM0
    linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  -- the shells `n < N`
  have hterm : ∀ n ∈ Finset.range N, K (βc - t) n ≤
      (if n < n₁ then 100 * (n₁ : ℝ) ^ 2 else 0) +
      (if n₁ ≤ n ∧ (n : ℝ) ≤ R then Cw * (n : ℝ) ^ b else 0) +
      Cm * (N : ℝ) ^ 2 * t ^ e := by
    intro n hn
    have hnN : n < N := Finset.mem_range.1 hn
    have hte : 0 ≤ t ^ e := Real.rpow_nonneg ht0'.le e
    have h3 : 0 ≤ Cm * (N : ℝ) ^ 2 * t ^ e := by positivity
    by_cases h1 : n < n₁
    · have h2nn : 0 ≤ (if n₁ ≤ n ∧ (n : ℝ) ≤ R then Cw * (n : ℝ) ^ b else 0) := by
        split_ifs
        · positivity
        · exact le_refl 0
      rw [ite_eq_left h1]
      have hn1 : (n : ℝ) + 1 ≤ n₁ := by exact_mod_cast h1
      have hsq : ((n : ℝ) + 1) ^ 2 ≤ (n₁ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn1 2
      have := (ht n).1
      linarith
    · rw [ite_eq_right h1]
      have hn1 : n₁ ≤ n := not_lt.1 h1
      have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn1
      have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hn₁ hn1
      by_cases h2 : (n : ℝ) ≤ R
      · rw [ite_eq_left ⟨hn1, h2⟩]
        have hup := (hw n hn0 h2).1.2
        have hpow : (n : ℝ) ^ (2 - 2 * E + ε) ≤ (n : ℝ) ^ b :=
          Real.rpow_le_rpow_of_exponent_le hn1r hb
        have := mul_le_mul_of_nonneg_left hpow hCw.le
        linarith
      · rw [ite_eq_right (fun h => h2 h.2)]
        have hRn : R ≤ (n : ℝ) := le_of_lt (not_le.1 h2)
        have hup := (hm n hRn).1
        have hnN' : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
          apply pow_le_pow_left₀ (Nat.cast_nonneg n)
          exact_mod_cast hnN.le
        have : Cm * (n : ℝ) ^ 2 * t ^ e ≤ Cm * (N : ℝ) ^ 2 * t ^ e := by gcongr
        linarith
  have hfin : ∑ n ∈ Finset.range N, K (βc - t) n ≤
      100 * (n₁ : ℝ) ^ 3 + Cw * ∑ n ∈ Finset.range (⌊R⌋₊ + 1), (n : ℝ) ^ b +
        8 * Cm * t ^ (e - 3 * (ν + κ)) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hA1 := h1_sum_ite_le (N := N) (L := n₁) (fun n => n < n₁)
      (fun _ => 100 * (n₁ : ℝ) ^ 2) (fun _ => by positivity) (fun n h => h)
    have hA2 := h1_sum_ite_le (N := N) (L := ⌊R⌋₊ + 1) (fun n => n₁ ≤ n ∧ (n : ℝ) ≤ R)
      (fun n => Cw * (n : ℝ) ^ b) (fun n => by positivity)
      (fun n h => Nat.lt_succ_of_le (Nat.le_floor h.2))
    beta_reduce at hA1 hA2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hA1
    rw [← Finset.mul_sum] at hA2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hte : 0 ≤ t ^ e := Real.rpow_nonneg ht0'.le e
    have hN3 : (N : ℝ) * (Cm * (N : ℝ) ^ 2 * t ^ e) ≤ 8 * Cm * t ^ (e - 3 * (ν + κ)) := by
      have hM3 : (N : ℝ) ^ 3 ≤ 8 * M ^ 3 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg N) hN2M 3
        have h8 : (2 * M) ^ 3 = 8 * M ^ 3 := by ring
        linarith
      have hMpow : M ^ 3 * t ^ e = t ^ (e - 3 * (ν + κ)) := by
        rw [hMdef, ← Real.rpow_natCast, ← Real.rpow_mul ht0'.le, ← Real.rpow_add ht0']
        congr 1
        push_cast
        ring
      calc (N : ℝ) * (Cm * (N : ℝ) ^ 2 * t ^ e) = Cm * t ^ e * (N : ℝ) ^ 3 := by ring
        _ ≤ Cm * t ^ e * (8 * M ^ 3) := by gcongr
        _ = 8 * Cm * (M ^ 3 * t ^ e) := by ring
        _ = 8 * Cm * t ^ (e - 3 * (ν + κ)) := by rw [hMpow]
    have hn13 : (n₁ : ℝ) * (100 * (n₁ : ℝ) ^ 2) = 100 * (n₁ : ℝ) ^ 3 := by ring
    linarith
  -- the far shells `n ≥ N`
  have hξk : ξ (βc - t) ^ k ≤ M ^ (k - 4) := by
    have h1 : ξ (βc - t) ^ k ≤ (t ^ (-ν - κ / 2)) ^ k :=
      pow_le_pow_left₀ hξpos.le hxi k
    have h2 : (t ^ (-ν - κ / 2)) ^ k = t ^ ((-ν - κ / 2) * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0'.le]
    have h3 : M ^ (k - 4) = t ^ (-(ν + κ) * ((k - 4 : ℕ) : ℝ)) := by
      rw [hMdef, ← Real.rpow_natCast, ← Real.rpow_mul ht0'.le]
    rw [h3]
    refine h1.trans (h2.le.trans ?_)
    apply Real.rpow_le_rpow_of_exponent_ge ht0' ht1.2.le
    rw [Nat.cast_sub hk4]
    push_cast
    linarith
  have htailterm : ∀ m : ℕ,
      K (βc - t) (m + N) ≤ Cf * k.factorial * (1 / ((m : ℝ) + 1) ^ 2) := by
    intro m
    have hmN : (N : ℝ) ≤ ((m + N : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left N m
    have hx2 : (2 : ℝ) ≤ ((m + N : ℕ) : ℝ) := by linarith
    have hn2 : 2 ≤ m + N := by exact_mod_cast hx2
    have h1 := hfar' (m + N) hn2
    have h2 := h1_far_term hk4 hξpos hM0 hξk (hMN.trans hmN) hx2
    have h3 : (k.factorial : ℝ) / ((m + N : ℕ) : ℝ) ^ 2 ≤
        k.factorial * (1 / ((m : ℝ) + 1) ^ 2) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left hkf.le (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      linarith
    calc K (βc - t) (m + N) ≤ Cf * (((m + N : ℕ) : ℝ) ^ 2 *
          Real.exp (-(2 * (((m + N : ℕ) : ℝ) - 1)) / ξ (βc - t))) := by
          rw [← mul_assoc]; exact h1
      _ ≤ Cf * ((k.factorial : ℝ) / ((m + N : ℕ) : ℝ) ^ 2) := by gcongr
      _ ≤ Cf * (k.factorial * (1 / ((m : ℝ) + 1) ^ 2)) := by gcongr
      _ = Cf * k.factorial * (1 / ((m : ℝ) + 1) ^ 2) := by ring
  have htail : ∑' m : ℕ, K (βc - t) (m + N) ≤ Cf * k.factorial * Z := by
    rw [hZdef, ← tsum_mul_left]
    exact ((summable_nat_add_iff N).2 hKs).tsum_le_tsum htailterm (hZs.mul_left _)
  rw [hCeq, ← hKs.sum_add_tsum_nat_add N]
  linarith

/-! ## The specific heat: upper bound -/

/-- `C(β_c - t) ≤ t ^ (-α - o(1))`. -/
theorem h1_C_upper {βc Δ E : ℝ} {C ξ : ℝ → ℝ} {K : ℝ → ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hsum : FluctuationSumBelow C K βc) (htriv : ShellTrivialBound K βc)
    (hwin : WindowShellLaw K βc E) (hmid : MiddleShellBound K βc E)
    (hfar : SwitchingTailBelow K ξ βc) (hξ : DisorderedCorrelationLength ξ βc E) :
    LogUpper (fun t => C (βc - t)) (-alphaExp E) := by
  intro ε₀ hε₀
  have hν := h1_nu_pos hdims
  have hE1 := h1_E_gt_one hdims
  have hE3 := h1_E_lt_three hdims
  have hα := h1_alpha_eq hdims
  have hα0 := h1_alpha_nonneg E
  set ν := nu E with hνdef
  set m3 := max (3 - 2 * E) 0 with hm3def
  have hm3a : 3 - 2 * E ≤ m3 := le_max_left _ _
  have hm3b : 0 ≤ m3 := le_max_right _ _
  set ε := min (ε₀ / (8 * ν)) ((E - 1) / 2) with hεdef
  have hε0 : 0 < ε := lt_min (by positivity) (by linarith)
  have hε1 : ε ≤ ε₀ / (8 * ν) := min_le_left _ _
  have hε2 : ε ≤ (E - 1) / 2 := min_le_right _ _
  have hνε : ν * ε ≤ ε₀ / 8 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ν)).1 hε1
    linarith
  set κ := min (ν / 2) (ε₀ / (4 * (2 * E + 3))) with hκdef
  have hκ0 : 0 < κ := lt_min (by linarith) (div_pos hε₀ (by linarith))
  have hκν : κ < ν := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hκE : κ * (2 * E + 3) ≤ ε₀ / 4 := by
    have hk' : κ ≤ ε₀ / (4 * (2 * E + 3)) := min_le_right _ _
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (2 * E + 3))).1 hk'
    linarith
  set p := m3 + ε with hpdef
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by
    rcases le_total (3 - 2 * E) 0 with h | h
    · rw [hpdef, hm3def, max_eq_right h]
      linarith
    · rw [hpdef, hm3def, max_eq_left h]
      linarith
  have hb : 2 - 2 * E + ε ≤ p - 1 := by linarith
  obtain ⟨A, B, D, hA, hB, hD, hev⟩ := h1_upper_core hdims hsum htriv hwin hmid hfar hξ
    (κ := κ) ⟨hκ0, hκν⟩ hε0 hb
  filter_upwards [hev, self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one,
    h1_ev_const_le_rpow_neg (d := ε₀ / 2) (c := A + B / p + D + 1) (by positivity)
      (by positivity)]
    with t ht ht0 ht1 hconst
  have ht0' : (0 : ℝ) < t := ht0
  have ht1' : t ≤ 1 := ht1.2.le
  set R := t ^ (-ν + κ) with hRdef
  have hR0 : 0 ≤ R := Real.rpow_nonneg ht0'.le _
  set T := t ^ (-alphaExp E - ε₀ / 2) with hTdef
  have hT1 : 1 ≤ T :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0' ht1' (by linarith)
  have hwinb : ∑ n ∈ Finset.range (⌊R⌋₊ + 1), (n : ℝ) ^ (p - 1) ≤ T / p := by
    refine (h1_power_sum_le hp0 hp1 ⌊R⌋₊).trans ?_
    apply div_le_div_of_nonneg_right _ hp0.le
    calc (⌊R⌋₊ : ℝ) ^ p ≤ R ^ p :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hR0) hp0.le
      _ = t ^ ((-ν + κ) * p) := by rw [hRdef, ← Real.rpow_mul ht0'.le]
      _ ≤ T := by
        apply Real.rpow_le_rpow_of_exponent_ge ht0' ht1'
        rw [hα, hpdef]
        have h1 := mul_nonneg hκ0.le hm3b
        have h2 := mul_nonneg hκ0.le hε0.le
        linarith
  have hmidb : t ^ ((ν - κ) * (2 * E - 2 * ε) - 3 * (ν + κ)) ≤ T := by
    apply Real.rpow_le_rpow_of_exponent_ge ht0' ht1'
    rw [hα]
    have h1 := mul_nonneg hκ0.le hε0.le
    have h2 := mul_nonneg hν.le (by linarith : (0 : ℝ) ≤ 2 * E - 3 + m3)
    linarith
  have hfinal : t ^ (-alphaExp E - ε₀) = T * t ^ (-(ε₀ / 2)) := by
    rw [hTdef, ← Real.rpow_add ht0']
    congr 1
    ring
  show C (βc - t) ≤ t ^ (-alphaExp E - ε₀)
  rw [hfinal]
  have hT0 : 0 ≤ T := by linarith
  have h1 : A ≤ A * T := le_mul_of_one_le_right hA hT1
  have h2 := mul_le_mul_of_nonneg_left hwinb hB
  have h3 := mul_le_mul_of_nonneg_left hmidb hD
  have h4 : (A + B / p + D) * T ≤ t ^ (-(ε₀ / 2)) * T :=
    mul_le_mul_of_nonneg_right (by linarith) hT0
  have h5 : B * (T / p) = B / p * T := by ring
  nlinarith

/-! ## The specific heat: lower bound -/

/-- `C(β_c - t) ≥ t ^ (-α + o(1))`. -/
theorem h1_C_lower {βc Δ E : ℝ} {C : ℝ → ℝ} {K : ℝ → ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hsum : FluctuationSumBelow C K βc) (hdiag : DiagonalLower K βc)
    (hwin : WindowShellLaw K βc E) :
    LogLower (fun t => C (βc - t)) (-alphaExp E) := by
  intro ε₀ hε₀
  obtain ⟨c, hc, hd⟩ := hdiag
  have hν := h1_nu_pos hdims
  have hE1 := h1_E_gt_one hdims
  have hα := h1_alpha_eq hdims
  by_cases hE : 3 / 2 ≤ E
  · have hα0 : alphaExp E = 0 := by
      rw [hα, max_eq_right (by linarith), mul_zero]
    filter_upwards [hsum, hd, h1_ev_rpow_le hε₀ (by positivity : (0 : ℝ) < 3 * c)]
      with t hs hdt htc
    obtain ⟨hK0, hKs, hCeq⟩ := hs
    show t ^ (-alphaExp E + ε₀) ≤ C (βc - t)
    rw [hα0, neg_zero, zero_add, hCeq]
    have := hKs.le_tsum 0 (fun j _ => hK0 j)
    linarith [hdt.1]
  · replace hE : E < 3 / 2 := not_le.1 hE
    set ν := nu E with hνdef
    have hαE : alphaExp E = ν * (3 - 2 * E) := by rw [hα, max_eq_left (by linarith)]
    set ε := ε₀ / (4 * ν) with hεdef
    have hε0 : 0 < ε := by positivity
    have hνε : ν * ε = ε₀ / 4 := by
      rw [hεdef]
      field_simp
    set κ := min (ν / 2) (ε₀ / 12) with hκdef
    have hκ0 : 0 < κ := lt_min (by linarith) (by positivity)
    have hκν : κ < ν := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hκ12 : κ ≤ ε₀ / 12 := min_le_right _ _
    obtain ⟨n₀, cw, hcw, Cw, hCw, hW⟩ := hwin κ ⟨hκ0, hκν⟩ ε hε0
    set n₁ : ℕ := max n₀ 1 with hn₁def
    have hn₁ : 1 ≤ n₁ := le_max_right _ _
    have hq : 2 - 2 * E - ε ≤ 0 := by linarith
    have hexp : -(ν - κ) = -ν + κ := by ring
    filter_upwards [hsum, hW, self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one,
      h1_ev_const_le_rpow_neg (d := ν - κ) (c := 2 * (n₁ : ℝ)) (by linarith) (by positivity),
      h1_ev_rpow_le (d := ε₀ / 2) (c := 3 * cw / 2) (by positivity) (by positivity)]
      with t hs hw ht0 ht1 hR htc
    have ht0' : (0 : ℝ) < t := ht0
    have ht1' : t ≤ 1 := ht1.2.le
    obtain ⟨hK0, hKs, hCeq⟩ := hs
    rw [hexp] at hR
    set R := t ^ (-ν + κ) with hRdef
    have hR0 : 0 < R := Real.rpow_pos_of_pos ht0' _
    set L := ⌊R⌋₊ + 1 with hLdef
    have hterm : ∀ n ∈ Finset.Ico n₁ L, cw * R ^ (2 - 2 * E - ε) ≤ K (βc - t) n := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hnR : (n : ℝ) ≤ R := by
        have : n ≤ ⌊R⌋₊ := Nat.lt_succ_iff.1 hn.2
        exact (Nat.cast_le.2 this).trans (Nat.floor_le hR0.le)
      have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn.1
      have hnpos : (0 : ℝ) < n := by
        have : 1 ≤ n := le_trans hn₁ hn.1
        exact_mod_cast this
      have h1 := (hw n hn0 hnR).1.1
      have h2 : R ^ (2 - 2 * E - ε) ≤ (n : ℝ) ^ (2 - 2 * E - ε) :=
        Real.rpow_le_rpow_of_nonpos hnpos hnR hq
      have := mul_le_mul_of_nonneg_left h2 hcw.le
      linarith
    have hcount : R / 2 ≤ ((L - n₁ : ℕ) : ℝ) := by
      have hn₁R : (n₁ : ℝ) ≤ R := by
        have : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
        linarith
      have hle : n₁ ≤ L := by
        have : n₁ ≤ ⌊R⌋₊ := Nat.le_floor hn₁R
        omega
      rw [Nat.cast_sub hle, hLdef]
      push_cast
      have := Nat.lt_floor_add_one R
      linarith
    have hsumlow : (R / 2) * (cw * R ^ (2 - 2 * E - ε)) ≤ ∑' n, K (βc - t) n := by
      calc (R / 2) * (cw * R ^ (2 - 2 * E - ε))
          ≤ ((L - n₁ : ℕ) : ℝ) * (cw * R ^ (2 - 2 * E - ε)) := by
            apply mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = ∑ n ∈ Finset.Ico n₁ L, cw * R ^ (2 - 2 * E - ε) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ico n₁ L, K (βc - t) n := Finset.sum_le_sum hterm
        _ ≤ ∑' n, K (βc - t) n := hKs.sum_le_tsum _ (fun j _ => hK0 j)
    have hRq : R * R ^ (2 - 2 * E - ε) = t ^ ((-ν + κ) * (2 - 2 * E - ε + 1)) := by
      rw [mul_comm, ← Real.rpow_add_one hR0.ne', hRdef, ← Real.rpow_mul ht0'.le]
    have hexp2 : t ^ (-alphaExp E + ε₀ / 2) ≤ t ^ ((-ν + κ) * (2 - 2 * E - ε + 1)) := by
      apply Real.rpow_le_rpow_of_exponent_ge ht0' ht1'
      rw [hαE]
      have h1 := mul_nonneg hκ0.le hε0.le
      have h2 := mul_nonneg hκ0.le (by linarith : (0 : ℝ) ≤ E)
      linarith
    have hsplit : t ^ (-alphaExp E + ε₀) = t ^ (-alphaExp E + ε₀ / 2) * t ^ (ε₀ / 2) := by
      rw [← Real.rpow_add ht0']
      congr 1
      ring
    show t ^ (-alphaExp E + ε₀) ≤ C (βc - t)
    rw [hsplit, hCeq]
    have hpos : 0 ≤ t ^ (-alphaExp E + ε₀ / 2) := Real.rpow_nonneg ht0'.le _
    calc t ^ (-alphaExp E + ε₀ / 2) * t ^ (ε₀ / 2)
        ≤ t ^ (-alphaExp E + ε₀ / 2) * (3 * cw / 2) := mul_le_mul_of_nonneg_left htc hpos
      _ ≤ t ^ ((-ν + κ) * (2 - 2 * E - ε + 1)) * (3 * cw / 2) :=
          mul_le_mul_of_nonneg_right hexp2 (by positivity)
      _ = 3 * ((R / 2) * (cw * R ^ (2 - 2 * E - ε))) := by rw [← hRq]; ring
      _ ≤ 3 * ∑' n, K (βc - t) n := by linarith

/-! ## The specific heat is bounded when `E > 3/2` -/

theorem h1_C_bounded {βc Δ E : ℝ} {C ξ : ℝ → ℝ} {K : ℝ → ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hsum : FluctuationSumBelow C K βc) (htriv : ShellTrivialBound K βc)
    (hdiag : DiagonalLower K βc) (hwin : WindowShellLaw K βc E) (hmid : MiddleShellBound K βc E)
    (hfar : SwitchingTailBelow K ξ βc) (hξ : DisorderedCorrelationLength ξ βc E)
    (hE : 3 / 2 < E) :
    BoundedAboveBelow (fun t => C (βc - t)) := by
  obtain ⟨c, hc, hd⟩ := hdiag
  have hν := h1_nu_pos hdims
  set ν := nu E with hνdef
  set ε := (2 * E - 3) / 4 with hεdef
  have hε0 : 0 < ε := by linarith
  have hνε : ν * ε = ν * (2 * E - 3) / 4 := by rw [hεdef]; ring
  set κ := min (ν / 2) (ν * (2 * E - 3) / (2 * (2 * E + 3))) with hκdef
  have hκ0 : 0 < κ :=
    lt_min (by linarith) (div_pos (mul_pos hν (by linarith)) (by linarith))
  have hκν : κ < ν := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hκE : κ * (2 * (2 * E + 3)) ≤ ν * (2 * E - 3) :=
    (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  obtain ⟨A, B, D, hA, hB, hD, hev⟩ := h1_upper_core hdims hsum htriv hwin hmid hfar hξ
    (κ := κ) (b := 2 - 2 * E + ε) ⟨hκ0, hκν⟩ hε0 le_rfl
  have hZa : Summable (fun n : ℕ => (n : ℝ) ^ (2 - 2 * E + ε)) :=
    Real.summable_nat_rpow.2 (by linarith)
  set Za := ∑' n : ℕ, (n : ℝ) ^ (2 - 2 * E + ε) with hZadef
  have hZa0 : 0 ≤ Za := tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine ⟨3 * c, by positivity, A + B * Za + D + 1, by positivity, ?_⟩
  filter_upwards [hsum, hd, hev, self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one]
    with t hs hdt hup ht0 ht1
  have ht0' : (0 : ℝ) < t := ht0
  obtain ⟨hK0, hKs, hCeq⟩ := hs
  constructor
  · show 3 * c ≤ C (βc - t)
    rw [hCeq]
    have := hKs.le_tsum 0 (fun j _ => hK0 j)
    linarith [hdt.1]
  · show C (βc - t) ≤ A + B * Za + D + 1
    have hS : ∑ n ∈ Finset.range (⌊t ^ (-ν + κ)⌋₊ + 1), (n : ℝ) ^ (2 - 2 * E + ε) ≤ Za :=
      hZa.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hX : t ^ ((ν - κ) * (2 * E - 2 * ε) - 3 * (ν + κ)) ≤ 1 := by
      apply Real.rpow_le_one ht0'.le ht1.2.le
      have h1 := mul_nonneg hκ0.le hε0.le
      linarith
    have h1 := mul_le_mul_of_nonneg_left hS hB
    have h2 := mul_le_mul_of_nonneg_left hX hD
    linarith

/-! ## The energy deficit -/

/-- Integrating the bounds on `C(β_c - s)` over `0 < s < t` gives the energy deficit. -/
theorem h1_energy {βc α : ℝ} {C u : ℝ → ℝ} (hα1 : α < 1 / 2)
    (hup : LogUpper (fun t => C (βc - t)) (-α)) (hlo : LogLower (fun t => C (βc - t)) (-α))
    (hint : EnergyIntegralBelow u C βc) :
    LogExp (fun t => u βc - u (βc - t)) (1 - α) := by
  obtain ⟨t₀, ht₀, hI⟩ := hint
  constructor
  · intro ε₀ hε₀
    set ε' := ε₀ / 2 with hε'def
    have hε'0 : 0 < ε' := by positivity
    have hr : -1 < -α + ε' := by linarith
    have hd : 0 < -α + ε' + 1 := by linarith
    obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hlo ε' hε'0)
    have hδ' : (0 : ℝ) < δ := hδ
    have hc : 0 < 1 / (3 * (-α + ε' + 1)) := by positivity
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ' ht₀),
      h1_ev_rpow_le (d := ε₀ - ε') (by linarith) hc] with t ht htc
    have htδ : t < δ := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have htt₀ : t < t₀ := lt_of_lt_of_le ht.2 (min_le_right _ _)
    obtain ⟨hii, heq⟩ := hI t ⟨ht.1, htt₀⟩
    show t ^ (1 - α + ε₀) ≤ u βc - u (βc - t)
    rw [heq]
    have hmono : ∫ s in (0 : ℝ)..t, s ^ (-α + ε') ≤ ∫ s in (0 : ℝ)..t, C (βc - s) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le
        (intervalIntegral.intervalIntegrable_rpow' hr) hii
      intro s hs
      exact hδs ⟨hs.1, hs.2.trans htδ⟩
    rw [integral_rpow (Or.inl hr), Real.zero_rpow hd.ne', sub_zero] at hmono
    have hsplit : t ^ (1 - α + ε₀) = t ^ (-α + ε' + 1) * t ^ (ε₀ - ε') := by
      rw [← Real.rpow_add ht.1]
      congr 1
      ring
    rw [hsplit]
    have hpos : 0 < t ^ (-α + ε' + 1) := Real.rpow_pos_of_pos ht.1 _
    calc t ^ (-α + ε' + 1) * t ^ (ε₀ - ε')
        ≤ t ^ (-α + ε' + 1) * (1 / (3 * (-α + ε' + 1))) := mul_le_mul_of_nonneg_left htc hpos.le
      _ = t ^ (-α + ε' + 1) / (-α + ε' + 1) / 3 := by
          field_simp
      _ ≤ (∫ s in (0 : ℝ)..t, C (βc - s)) / 3 := by gcongr
  · intro ε₀ hε₀
    set ε' := min (ε₀ / 2) (1 / 4) with hε'def
    have hε'0 : 0 < ε' := lt_min (by positivity) (by norm_num)
    have hε'1 : ε' ≤ ε₀ / 2 := min_le_left _ _
    have hε'2 : ε' ≤ 1 / 4 := min_le_right _ _
    have hr : -1 < -α - ε' := by linarith
    have hd : 0 < -α - ε' + 1 := by linarith
    have hc : 0 < 3 * (-α - ε' + 1) := by linarith
    obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hup ε' hε'0)
    have hδ' : (0 : ℝ) < δ := hδ
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ' ht₀),
      h1_ev_rpow_le (d := ε₀ - ε') (by linarith) hc] with t ht htc
    have htδ : t < δ := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have htt₀ : t < t₀ := lt_of_lt_of_le ht.2 (min_le_right _ _)
    obtain ⟨hii, heq⟩ := hI t ⟨ht.1, htt₀⟩
    show u βc - u (βc - t) ≤ t ^ (1 - α - ε₀)
    rw [heq]
    have hmono : ∫ s in (0 : ℝ)..t, C (βc - s) ≤ ∫ s in (0 : ℝ)..t, s ^ (-α - ε') := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le hii
        (intervalIntegral.intervalIntegrable_rpow' hr)
      intro s hs
      exact hδs ⟨hs.1, hs.2.trans htδ⟩
    rw [integral_rpow (Or.inl hr), Real.zero_rpow hd.ne', sub_zero] at hmono
    have hsplit : t ^ (-α - ε' + 1) = t ^ (1 - α - ε₀) * t ^ (ε₀ - ε') := by
      rw [← Real.rpow_add ht.1]
      congr 1
      ring
    have hpos : 0 < t ^ (1 - α - ε₀) := Real.rpow_pos_of_pos ht.1 _
    calc (∫ s in (0 : ℝ)..t, C (βc - s)) / 3
        ≤ t ^ (-α - ε' + 1) / (-α - ε' + 1) / 3 := by gcongr
      _ = t ^ (1 - α - ε₀) * t ^ (ε₀ - ε') / (3 * (-α - ε' + 1)) := by
          rw [hsplit, div_div, mul_comm (-α - ε' + 1) 3]
      _ ≤ t ^ (1 - α - ε₀) * (3 * (-α - ε' + 1)) / (3 * (-α - ε' + 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htc hpos.le) hc.le
      _ = t ^ (1 - α - ε₀) := by rw [mul_div_assoc, div_self hc.ne', mul_one]

/-! ## Theorem 2.1(i) -/

/-- Theorem 2.1(i), the disordered side: `C(β_c - t) = t ^ (-α + o(1))` and
`u(β_c) - u(β_c - t) = t ^ (1 - α + o(1))`; if `E > 3/2`, `C(β_c - t)` stays bounded above and
below by positive constants. -/
theorem thm_2_1_i_proof {βc Δ E : ℝ} {C u ξ : ℝ → ℝ} {K : ℝ → ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hsum : FluctuationSumBelow C K βc) (htriv : ShellTrivialBound K βc) (hdiag : DiagonalLower K βc)
    (hwin : WindowShellLaw K βc E) (hmid : MiddleShellBound K βc E)
    (hfar : SwitchingTailBelow K ξ βc) (hξ : DisorderedCorrelationLength ξ βc E)
    (hint : EnergyIntegralBelow u C βc) :
    LogExp (fun t => C (βc - t)) (-alphaExp E) ∧
      LogExp (fun t => u βc - u (βc - t)) (1 - alphaExp E) ∧
      (3 / 2 < E → BoundedAboveBelow (fun t => C (βc - t))) := by
  have hlo := h1_C_lower hdims hsum hdiag hwin
  have hup := h1_C_upper hdims hsum htriv hwin hmid hfar hξ
  exact ⟨⟨hlo, hup⟩, h1_energy (h1_alpha_lt_half hdims) hup hlo hint,
    fun hE => h1_C_bounded hdims hsum htriv hdiag hwin hmid hfar hξ hE⟩

end IsingScalingLaws
