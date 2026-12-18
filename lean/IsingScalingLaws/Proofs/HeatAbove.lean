-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Defs.Basic
public import IsingScalingLaws.Defs.Hypotheses
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The ordered energy fluctuation and the energy above the critical point

This file proves three results about the ordered side of the critical point:

* the energy excess `u(β_c + t) - u(β_c)` is at most `t ^ (1 - α - o(1))`;
* if `ξ'(β_c + t) ≤ t ^ (-ν - o(1))`, the shells at distance at least `t ^ (-ν - b)` contribute
  less than every power of `t` to the energy fluctuation sum, for each fixed `b > 0`;
* given that bound on `ξ'`, the energy fluctuation `S⁺(β_c + t)` is `t ^ (-α + o(1))`, the energy
  increment `u(β_c + t) - u(β_c)` is `t ^ (1 - α + o(1))`, and `S⁺` stays bounded above and below
  by positive constants when `E > 3/2`.

The shell sum is split into four ranges (small distances, the window, the middle range and the
far tail); each range is bounded by a power of `t` times a fixed summable weight.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingScalingLaws

/-! ## Elementary facts about the exponents -/

theorem h2_E_gt_one {Δ E : ℝ} (hdims : CriticalDims Δ E) : 1 < E := by
  obtain ⟨h1, -, h3, -⟩ := hdims
  linarith

theorem h2_three_sub_E_pos {Δ E : ℝ} (hdims : CriticalDims Δ E) : 0 < 3 - E := by
  obtain ⟨-, -, -, h4⟩ := hdims
  linarith

theorem h2_nu_pos {Δ E : ℝ} (hdims : CriticalDims Δ E) : 0 < nu E := by
  unfold nu
  exact div_pos one_pos (h2_three_sub_E_pos hdims)

theorem h2_nu_mul {Δ E : ℝ} (hdims : CriticalDims Δ E) : nu E * (3 - E) = 1 := by
  unfold nu
  rw [one_div, inv_mul_cancel₀ (h2_three_sub_E_pos hdims).ne']

/-- `ν E = 3ν - 1`. -/
theorem h2_nu_mul_E {Δ E : ℝ} (hdims : CriticalDims Δ E) : nu E * E = 3 * nu E - 1 := by
  have := h2_nu_mul hdims
  linarith

/-- `ν (3 - 2E) = 2 - 3ν`. -/
theorem h2_nu_mul_three_sub {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    nu E * (3 - 2 * E) = 2 - 3 * nu E := by
  have := h2_nu_mul hdims
  linarith

theorem h2_alpha_ge {E : ℝ} : 2 - 3 * nu E ≤ alphaExp E := le_max_left _ _

theorem h2_alpha_nonneg {E : ℝ} : 0 ≤ alphaExp E := le_max_right _ _

/-- `ν (3 - 2E + x)_+ ≤ α + ν x` for `x ≥ 0`. -/
theorem h2_nu_mul_max_le {Δ E x : ℝ} (hdims : CriticalDims Δ E) (hx : 0 ≤ x) :
    nu E * max (3 - 2 * E + x) 0 ≤ alphaExp E + nu E * x := by
  have hν := h2_nu_pos hdims
  have h3 := h2_nu_mul_three_sub hdims
  have ha := @h2_alpha_ge E
  have ha0 := @h2_alpha_nonneg E
  rcases le_total (3 - 2 * E + x) 0 with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

theorem h2_exists_small4 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ η < a ∧ η < b ∧ η < c ∧ η < d := by
  refine ⟨min (min a b) (min c d) / 2, by positivity, ?_, ?_, ?_, ?_⟩
  · have := min_le_left (min a b) (min c d)
    have := min_le_left a b
    have : 0 < min (min a b) (min c d) := by positivity
    linarith
  · have := min_le_left (min a b) (min c d)
    have := min_le_right a b
    have : 0 < min (min a b) (min c d) := by positivity
    linarith
  · have := min_le_right (min a b) (min c d)
    have := min_le_left c d
    have : 0 < min (min a b) (min c d) := by positivity
    linarith
  · have := min_le_right (min a b) (min c d)
    have := min_le_right c d
    have : 0 < min (min a b) (min c d) := by positivity
    linarith

/-! ## Powers of a small parameter -/

/-- If `b < a` then `D t ^ a ≤ t ^ b` for all small `t > 0`. -/
theorem h2_absorb {a b : ℝ} (hab : b < a) (D : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), D * t ^ a ≤ t ^ b := by
  have hab' : 0 < a - b := sub_pos.2 hab
  have hcont : Tendsto (fun t : ℝ => t ^ (a - b)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const hab'.le).tendsto 0
    rw [Real.zero_rpow hab'.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpos : (0 : ℝ) < 1 / (|D| + 1) := by positivity
  filter_upwards [hcont.eventually (gt_mem_nhds hpos), self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  have hsplit : t ^ a = t ^ (a - b) * t ^ b := by
    rw [← Real.rpow_add ht0']
    ring_nf
  have hp1 : 0 ≤ t ^ (a - b) := Real.rpow_nonneg ht0'.le _
  have hp2 : 0 < t ^ b := Real.rpow_pos_of_pos ht0' _
  have h1 : |D| * t ^ (a - b) ≤ 1 := by
    calc |D| * t ^ (a - b) ≤ (|D| + 1) * t ^ (a - b) := by nlinarith [abs_nonneg D]
      _ ≤ (|D| + 1) * (1 / (|D| + 1)) := by gcongr
      _ = 1 := by field_simp
  calc D * t ^ a = (D * t ^ (a - b)) * t ^ b := by rw [hsplit]; ring
    _ ≤ (|D| * t ^ (a - b)) * t ^ b := by
        gcongr
        exact le_abs_self D
    _ ≤ 1 * t ^ b := by gcongr
    _ = t ^ b := one_mul _

/-- If `p < 0` then `t ^ p ≥ D` for all small `t > 0`. -/
theorem h2_large {p : ℝ} (hp : p < 0) (D : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), D ≤ t ^ p := by
  filter_upwards [h2_absorb hp D] with t ht
  simpa [Real.rpow_zero] using ht

/-- `D exp(-t ^ (-s) / 4) ≤ t ^ p` for all small `t > 0`, for `s > 0` and every `p`. -/
theorem h2_exp_small {s : ℝ} (hs : 0 < s) (p D : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), D * Real.exp (-(t ^ (-s)) / 4) ≤ t ^ p := by
  have hy : Tendsto (fun t : ℝ => t ^ (-s)) (𝓝[>] 0) atTop := by
    have h1 := (tendsto_rpow_atTop hs).comp tendsto_inv_nhdsGT_zero
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    simp only [Function.comp, Real.inv_rpow ht', Real.rpow_neg ht']
  have hlim :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / s) (1 / 4) (by norm_num)).comp hy
  have hpos : (0 : ℝ) < 1 / (|D| + 1) := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds hpos), self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  simp only [Function.comp] at ht
  set y := t ^ (-s) with hy_def
  have hy0 : 0 < y := Real.rpow_pos_of_pos ht0' _
  have hY : 0 < y ^ (p / s) := Real.rpow_pos_of_pos hy0 _
  have htp : t ^ p = 1 / y ^ (p / s) := by
    rw [hy_def, ← Real.rpow_mul ht0'.le, one_div, ← Real.rpow_neg ht0'.le]
    congr 1
    field_simp
  have hexp : Real.exp (-y / 4) = Real.exp (-(1 / 4) * y) := by ring_nf
  rw [htp, hexp, le_div_iff₀ hY]
  have hE : 0 < Real.exp (-(1 / 4) * y) := Real.exp_pos _
  calc D * Real.exp (-(1 / 4) * y) * y ^ (p / s)
      ≤ |D| * (y ^ (p / s) * Real.exp (-(1 / 4) * y)) := by
        rw [mul_assoc, mul_comm (Real.exp _)]
        gcongr
        exact le_abs_self D
    _ ≤ (|D| + 1) * (1 / (|D| + 1)) :=
        mul_le_mul (by linarith) ht.le (by positivity) (by positivity)
    _ = 1 := by field_simp

/-- For `x ≥ 2`, the floor `⌊x⌋₊` lies between `x / 2` and `x`, and is at least `1`. -/
theorem h2_floor_bounds {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x ∧ (1 : ℝ) ≤ ⌊x⌋₊ := by
  have h1 := Nat.lt_floor_add_one x
  have h2 := Nat.floor_le (by linarith : (0 : ℝ) ≤ x)
  exact ⟨by linarith, h2, by linarith⟩

/-! ## Proposition 2.7: the energy excess -/

theorem prop_2_7_proof {βc Δ E : ℝ} {u : ℝ → ℝ} (hdims : CriticalDims Δ E)
    (hex : EnergyExcessSplit u βc E) :
    LogUpper (fun t => u (βc + t) - u βc) (1 - alphaExp E) := by
  intro ε₀ hε₀
  have hν := h2_nu_pos hdims
  have hνE := h2_nu_mul_E hdims
  have hE1 := h2_E_gt_one hdims
  have ha := @h2_alpha_ge E
  obtain ⟨η, hη0, hη1, hη2, hη3, hη4⟩ := h2_exists_small4 (half_pos hν) one_half_pos
    (div_pos hε₀ (by positivity : 0 < nu E + E)) (div_pos hε₀ (by positivity : 0 < 3 * nu E))
  have hηa : η * (nu E + E) < ε₀ := (lt_div_iff₀ (by positivity)).1 hη3
  have hηb : η * (3 * nu E) < ε₀ := (lt_div_iff₀ (by positivity)).1 hη4
  obtain ⟨C, hC, hev⟩ := hex η ⟨hη0, by linarith⟩ η hη0
  set m := max (3 - 2 * E + 2 * η) 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  have hmax := h2_nu_mul_max_le hdims (x := 2 * η) (by linarith)
  have he1 : 1 - alphaExp E - ε₀ < (-nu E + η) * (-E + η) := by nlinarith
  have he2 : 1 - alphaExp E - ε₀ < 1 + (-nu E + η) * (m + η) := by nlinarith
  filter_upwards [hev, Ioo_mem_nhdsGT one_pos, h2_large (p := -nu E + η) (by linarith) 2,
    h2_absorb he1 (2 * (C / (2 : ℝ) ^ (-E + η))), h2_absorb he2 (2 * (C / η))]
    with t ht ht01 hx2 hA1 hA2
  obtain ⟨ht0, ht1⟩ := ht01
  set x := t ^ (-nu E + η) with hx
  have hr : (windowRadius E η t : ℝ) = (⌊x⌋₊ : ℝ) := rfl
  rw [hr] at ht
  set r := (⌊x⌋₊ : ℝ) with hr_def
  obtain ⟨hrx2, hrx, hr1⟩ := h2_floor_bounds hx2
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < x := by linarith
  -- the first term
  have hT1 : C * r ^ (-E + η) ≤ (C / (2 : ℝ) ^ (-E + η)) * t ^ ((-nu E + η) * (-E + η)) := by
    have h1 : r ^ (-E + η) ≤ (x / 2) ^ (-E + η) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hrx2 (by linarith)
    have h2 : (x / 2) ^ (-E + η) = t ^ ((-nu E + η) * (-E + η)) / (2 : ℝ) ^ (-E + η) := by
      rw [Real.div_rpow hx0.le (by norm_num), hx, ← Real.rpow_mul ht0.le]
    calc C * r ^ (-E + η) ≤ C * (x / 2) ^ (-E + η) := by gcongr
      _ = (C / (2 : ℝ) ^ (-E + η)) * t ^ ((-nu E + η) * (-E + η)) := by rw [h2]; ring
  -- the second term
  have hT2 : C * t * r ^ m * Real.log r ≤ (C / η) * t ^ (1 + (-nu E + η) * (m + η)) := by
    have hlog : Real.log r ≤ r ^ η / η := Real.log_le_rpow_div hr0.le hη0
    have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hr1
    have h1 : r ^ m * r ^ η = r ^ (m + η) := (Real.rpow_add hr0 m η).symm
    have h2 : r ^ (m + η) ≤ x ^ (m + η) := Real.rpow_le_rpow hr0.le hrx (by linarith)
    have h3 : t * x ^ (m + η) = t ^ (1 + (-nu E + η) * (m + η)) := by
      rw [hx, ← Real.rpow_mul ht0.le, Real.rpow_add ht0, Real.rpow_one]
    have hrm : 0 ≤ r ^ m := Real.rpow_nonneg hr0.le _
    calc C * t * r ^ m * Real.log r ≤ C * t * r ^ m * (r ^ η / η) := by gcongr
      _ = (C / η) * (t * (r ^ m * r ^ η)) := by field_simp
      _ ≤ (C / η) * (t * x ^ (m + η)) := by rw [h1]; gcongr
      _ = (C / η) * t ^ (1 + (-nu E + η) * (m + η)) := by rw [h3]
  have hb : 0 < t ^ (1 - alphaExp E - ε₀) := Real.rpow_pos_of_pos ht0 _
  calc u (βc + t) - u βc ≤ C * r ^ (-E + η) + C * t * r ^ m * Real.log r := ht
    _ ≤ (C / (2 : ℝ) ^ (-E + η)) * t ^ ((-nu E + η) * (-E + η)) +
          (C / η) * t ^ (1 + (-nu E + η) * (m + η)) := add_le_add hT1 hT2
    _ ≤ t ^ (1 - alphaExp E - ε₀) := by linarith

/-! ## The far tail (Lemma 3.3, the far bonds) -/

/-- `y ^ 2 exp(-y / 4) ≤ 6144 / y ^ 2` for `y > 0`, from `exp(y / 4) ≥ (y / 4) ^ 4 / 4!`. -/
theorem h2_sq_exp_le {y : ℝ} (hy : 0 < y) : y ^ 2 * Real.exp (-y / 4) ≤ 6144 / y ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (y / 4) (by positivity) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf, show (y / 4) ^ 4 / 24 = y ^ 4 / 6144 by ring, div_le_iff₀ (by norm_num)] at h
  have hE : Real.exp (-y / 4) * Real.exp (y / 4) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hE0 : 0 < Real.exp (-y / 4) := Real.exp_pos _
  rw [le_div_iff₀ (by positivity)]
  calc y ^ 2 * Real.exp (-y / 4) * y ^ 2 = y ^ 4 * Real.exp (-y / 4) := by ring
    _ ≤ Real.exp (y / 4) * 6144 * Real.exp (-y / 4) := by gcongr
    _ = 6144 * (Real.exp (-y / 4) * Real.exp (y / 4)) := by ring
    _ = 6144 := by rw [hE, mul_one]

/-- `y ^ 2 = y ^ (3 + η) y ^ (-(1 + η))` for `y > 0`. -/
theorem h2_sq_split {y η : ℝ} (hy : 0 < y) : y ^ 2 = y ^ (3 + η) * y ^ (-(1 + η)) := by
  rw [← Real.rpow_add hy, show (3 + η) + -(1 + η) = (2 : ℝ) by ring, Real.rpow_two]

/-- The weight `(n + 1) ^ (-s)` is summable for `s > 1`. -/
theorem h2_weight_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hs)
  refine h.congr (fun n => ?_)
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Real.rpow_neg hn]
  push_cast
  rfl

/-- One shell of the far tail: if `k n ≤ C n² e^{-(n-2)/ξ}` for `n ≥ 2`, then for `n ≥ L ≥ 5`,
`k n ≤ 6144 C ξ⁴ e^{-L/(4ξ)} (n + 1) ^ (-s)` for every `s ≤ 2`. -/
theorem h2_tail_pointwise {k : ℕ → ℝ} {C ξ L s : ℝ} (hC : 0 < C) (hξ : 0 < ξ) (hL : 5 ≤ L)
    (hs : s ≤ 2) (hk : ∀ n : ℕ, 2 ≤ n → k n ≤ C * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) - 2) / ξ))
    (n : ℕ) (hn : L ≤ n) :
    k n ≤ C * 6144 * ξ ^ 4 * Real.exp (-(L / ξ) / 4) * ((n : ℝ) + 1) ^ (-s) := by
  have hn5 : (5 : ℝ) ≤ n := hL.trans hn
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set y := ((n : ℝ) + 1) / ξ with hy
  have hy0 : 0 < y := by positivity
  have hexp1 : Real.exp (-((n : ℝ) - 2) / ξ) ≤ Real.exp (-y / 4) * Real.exp (-y / 4) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have : -y / 4 + -y / 4 = (-((n : ℝ) + 1) / 2) / ξ := by rw [hy]; ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hξ.le
  have hexp2 : Real.exp (-y / 4) ≤ Real.exp (-(L / ξ) / 4) := by
    apply Real.exp_le_exp.2
    have : L / ξ ≤ y := div_le_div_of_nonneg_right (by linarith) hξ.le
    linarith
  have hsq : ((n : ℝ) + 1) ^ 2 * Real.exp (-y / 4) ≤ 6144 * ξ ^ 4 / ((n : ℝ) + 1) ^ 2 := by
    have h := h2_sq_exp_le hy0
    have e1 : ((n : ℝ) + 1) ^ 2 = ξ ^ 2 * y ^ 2 := by rw [hy]; field_simp
    have e2 : 6144 * ξ ^ 4 / ((n : ℝ) + 1) ^ 2 = ξ ^ 2 * (6144 / y ^ 2) := by
      rw [hy]; field_simp
    rw [e2, e1, mul_assoc]
    gcongr
  have hw : 1 / ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ (-s) := by
    have h1 : ((n : ℝ) + 1) ^ (-(2 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : ((n : ℝ) + 1) ^ (-(2 : ℝ)) = 1 / ((n : ℝ) + 1) ^ 2 := by
      rw [Real.rpow_neg hn1.le, Real.rpow_two, one_div]
    linarith
  have hnsq : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hE0 : 0 < Real.exp (-y / 4) := Real.exp_pos _
  calc k n ≤ C * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) - 2) / ξ) := hk n hn2
    _ ≤ C * ((n : ℝ) + 1) ^ 2 * (Real.exp (-y / 4) * Real.exp (-y / 4)) := by gcongr
    _ = C * (((n : ℝ) + 1) ^ 2 * Real.exp (-y / 4)) * Real.exp (-y / 4) := by ring
    _ ≤ C * (6144 * ξ ^ 4 / ((n : ℝ) + 1) ^ 2) * Real.exp (-(L / ξ) / 4) := by gcongr
    _ = C * 6144 * ξ ^ 4 * Real.exp (-(L / ξ) / 4) * (1 / ((n : ℝ) + 1) ^ 2) := by ring
    _ ≤ C * 6144 * ξ ^ 4 * Real.exp (-(L / ξ) / 4) * ((n : ℝ) + 1) ^ (-s) := by gcongr

/-- With `ξ'(β_c + t) ≤ t ^ (-ν - b/2)` and the cutoff `L = t ^ (-ν - b)`, the coefficient
`D ξ'⁴ e^{-L/(4ξ')}` of the far-tail bound is smaller than every power of `t`. -/
theorem h2_tail_coeff {βc E : ℝ} {ξp : ℝ → ℝ}
    (hξ : LogUpper (fun t => ξp (βc + t)) (-nu E)) (hpos : ∀ t > 0, 0 < ξp (βc + t))
    {b : ℝ} (hb : 0 < b) (q : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      D * ξp (βc + t) ^ 4 * Real.exp (-(t ^ (-nu E - b) / ξp (βc + t)) / 4) ≤ t ^ q := by
  filter_upwards [hξ (b / 2) (half_pos hb), self_mem_nhdsWithin,
    h2_exp_small (half_pos hb) (q - 4 * (-nu E - b / 2)) D] with t hξt ht0 hexp
  have ht : (0 : ℝ) < t := ht0
  have hξ0 : 0 < ξp (βc + t) := hpos t ht
  have hξt' : ξp (βc + t) ≤ t ^ (-nu E - b / 2) := hξt
  have h4 : ξp (βc + t) ^ 4 ≤ t ^ (4 * (-nu E - b / 2)) := by
    have : t ^ (4 * (-nu E - b / 2)) = (t ^ (-nu E - b / 2)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1
      push_cast
      ring
    rw [this]
    gcongr
  have hL : t ^ (-(b / 2)) ≤ t ^ (-nu E - b) / ξp (βc + t) := by
    have h1 : t ^ (-nu E - b) / t ^ (-nu E - b / 2) = t ^ (-(b / 2)) := by
      rw [← Real.rpow_sub ht]
      congr 1
      ring
    rw [← h1]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht.le _) hξ0 hξt'
  have he : Real.exp (-(t ^ (-nu E - b) / ξp (βc + t)) / 4) ≤
      Real.exp (-(t ^ (-(b / 2))) / 4) := by
    apply Real.exp_le_exp.2
    linarith
  have hT : 0 ≤ t ^ (4 * (-nu E - b / 2)) := Real.rpow_nonneg ht.le _
  calc D * ξp (βc + t) ^ 4 * Real.exp (-(t ^ (-nu E - b) / ξp (βc + t)) / 4)
      ≤ D * t ^ (4 * (-nu E - b / 2)) * Real.exp (-(t ^ (-(b / 2))) / 4) := by gcongr
    _ = t ^ (4 * (-nu E - b / 2)) * (D * Real.exp (-(t ^ (-(b / 2))) / 4)) := by ring
    _ ≤ t ^ (4 * (-nu E - b / 2)) * t ^ (q - 4 * (-nu E - b / 2)) := by gcongr
    _ = t ^ q := by
        rw [← Real.rpow_add ht]
        congr 1
        ring

theorem lemma_3_3_tail_proof {βc Δ E : ℝ} {ξp : ℝ → ℝ} {K : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hK : TruncatedTailAbove K ξp βc)
    (hξ : LogUpper (fun t => ξp (βc + t)) (-nu E)) :
    ∀ b > 0, SuperPolySmall
      (fun t => 3 * ∑' n : ℕ, if t ^ (-nu E - b) ≤ (n : ℝ) then K (βc + t) n else 0) := by
  intro b hb q hq
  have hν := h2_nu_pos hdims
  obtain ⟨C, hC, hKt⟩ := hK
  have hpos : ∀ t > 0, 0 < ξp (βc + t) := fun t ht => (hKt (βc + t) (by linarith)).1
  have hWs := h2_weight_summable (s := 2) (by norm_num)
  set W := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 : ℝ)) with hW
  have hW0 : 0 ≤ W := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  filter_upwards [self_mem_nhdsWithin, h2_large (p := -nu E - b) (by linarith) 5,
    h2_tail_coeff hξ hpos hb (q : ℝ) (D := 3 * W * C * 6144) (by positivity)]
    with t ht0 hL5 hcoef
  rw [Real.rpow_natCast] at hcoef
  have ht : (0 : ℝ) < t := ht0
  obtain ⟨hξ0, hKn⟩ := hKt (βc + t) (by linarith)
  have hA0 : 0 ≤ C * 6144 * ξp (βc + t) ^ 4 *
      Real.exp (-(t ^ (-nu E - b) / ξp (βc + t)) / 4) := by positivity
  have hbound : ∀ n : ℕ, (if t ^ (-nu E - b) ≤ (n : ℝ) then K (βc + t) n else 0) ≤
      (C * 6144 * ξp (βc + t) ^ 4 * Real.exp (-(t ^ (-nu E - b) / ξp (βc + t)) / 4)) *
        ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
    intro n
    split_ifs with hn
    · exact h2_tail_pointwise hC hξ0 hL5 le_rfl (fun m hm => (hKn m hm).2) n hn
    · exact mul_nonneg hA0 (Real.rpow_nonneg (by positivity) _)
  have hnonneg : ∀ n : ℕ, 0 ≤ (if t ^ (-nu E - b) ≤ (n : ℝ) then K (βc + t) n else 0) := by
    intro n
    split_ifs with hn
    · have h5 : (5 : ℝ) ≤ n := hL5.trans hn
      have : 2 ≤ n := by
        have : (2 : ℝ) ≤ n := by linarith
        exact_mod_cast this
      exact (hKn n this).1
    · exact le_rfl
  have hsm := hWs.mul_left
    (C * 6144 * ξp (βc + t) ^ 4 * Real.exp (-(t ^ (-nu E - b) / ξp (βc + t)) / 4))
  have hsum := Summable.of_nonneg_of_le hnonneg hbound hsm
  have htsum := hsum.tsum_le_tsum hbound hsm
  rw [tsum_mul_left] at htsum
  calc 3 * ∑' n : ℕ, (if t ^ (-nu E - b) ≤ (n : ℝ) then K (βc + t) n else 0)
      ≤ 3 * ((C * 6144 * ξp (βc + t) ^ 4 *
          Real.exp (-(t ^ (-nu E - b) / ξp (βc + t)) / 4)) * W) := by gcongr
    _ = 3 * W * C * 6144 * ξp (βc + t) ^ 4 *
          Real.exp (-(t ^ (-nu E - b) / ξp (βc + t)) / 4) := by ring
    _ ≤ t ^ q := hcoef

/-! ## Theorem 2.1(ii): the four ranges of the shell sum -/

/-- Small distances: `(n + 1)² ≤ N ^ (3 + η) (n + 1) ^ (-(1 + η))` for `n + 1 ≤ N`. -/
theorem h2_piece_small {η : ℝ} (hη : 0 ≤ η) {n N : ℕ} (hn : n + 1 ≤ N) :
    ((n : ℝ) + 1) ^ 2 ≤ (N : ℝ) ^ (3 + η) * ((n : ℝ) + 1) ^ (-(1 + η)) := by
  have hy : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
  rw [h2_sq_split (η := η) hy]
  gcongr

/-- The window: `n ^ p ≤ 2 ^ (-p) 2 ^ m x ^ m (n + 1) ^ (-(1 + η))` for `1 ≤ n ≤ x`, `p ≤ 0` and
`p + 1 + η ≤ m`, `m ≥ 0`. -/
theorem h2_piece_window {p m η x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (hp : p ≤ 0)
    (hm : p + 1 + η ≤ m) (hm0 : 0 ≤ m) :
    (n : ℝ) ^ p ≤ 2 ^ (-p) * 2 ^ m * x ^ m * ((n : ℝ) + 1) ^ (-(1 + η)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2p : (2 : ℝ) ^ (-p) * (2 : ℝ) ^ p = 1 := by
    rw [← Real.rpow_add two_pos]
    simp
  have step1 : (n : ℝ) ^ p ≤ 2 ^ (-p) * ((n : ℝ) + 1) ^ p := by
    have h1 : (2 * (n : ℝ)) ^ p ≤ ((n : ℝ) + 1) ^ p :=
      Real.rpow_le_rpow_of_nonpos hy (by linarith) hp
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
    calc (n : ℝ) ^ p = 2 ^ (-p) * (2 ^ p * (n : ℝ) ^ p) := by rw [← mul_assoc, h2p, one_mul]
      _ ≤ 2 ^ (-p) * ((n : ℝ) + 1) ^ p := by gcongr
  have step2 : ((n : ℝ) + 1) ^ p = ((n : ℝ) + 1) ^ (p + 1 + η) * ((n : ℝ) + 1) ^ (-(1 + η)) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have step3 : ((n : ℝ) + 1) ^ (p + 1 + η) ≤ ((n : ℝ) + 1) ^ m :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hm
  have step4 : ((n : ℝ) + 1) ^ m ≤ 2 ^ m * x ^ m := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow hy.le (by linarith) hm0
  have hw : 0 ≤ ((n : ℝ) + 1) ^ (-(1 + η)) := Real.rpow_nonneg hy.le _
  calc (n : ℝ) ^ p ≤ 2 ^ (-p) * ((n : ℝ) + 1) ^ p := step1
    _ = 2 ^ (-p) * (((n : ℝ) + 1) ^ (p + 1 + η) * ((n : ℝ) + 1) ^ (-(1 + η))) := by rw [step2]
    _ ≤ 2 ^ (-p) * ((2 ^ m * x ^ m) * ((n : ℝ) + 1) ^ (-(1 + η))) := by
        gcongr
        exact step3.trans step4
    _ = 2 ^ (-p) * 2 ^ m * x ^ m * ((n : ℝ) + 1) ^ (-(1 + η)) := by ring

/-- The middle range: `n² ≤ 2 ^ (3 + η) L ^ (3 + η) (n + 1) ^ (-(1 + η))` for `n < L`, `L ≥ 1`. -/
theorem h2_piece_mid {η L : ℝ} {n : ℕ} (hη : 0 ≤ η) (hL : 1 ≤ L) (hnL : (n : ℝ) < L) :
    (n : ℝ) ^ 2 ≤ 2 ^ (3 + η) * L ^ (3 + η) * ((n : ℝ) + 1) ^ (-(1 + η)) := by
  have hy : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnsq : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h1 : ((n : ℝ) + 1) ^ (3 + η) ≤ 2 ^ (3 + η) * L ^ (3 + η) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow hy.le (by linarith) (by linarith)
  calc (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := hnsq
    _ = ((n : ℝ) + 1) ^ (3 + η) * ((n : ℝ) + 1) ^ (-(1 + η)) := h2_sq_split hy
    _ ≤ 2 ^ (3 + η) * L ^ (3 + η) * ((n : ℝ) + 1) ^ (-(1 + η)) := by
        gcongr

/-- The four-range bound. For small `η > 0`, the shell sums at `β_c + t` are summable and
`S⁺(β_c + t) ≤ D₁ + D₂ t ^ ((-ν + η)(3 - 2E + 2η)_+) + D₃ t ^ ((-ν - η)(3 + η) + (ν - η)(2E - 2η))`
for all small `t > 0`. -/
theorem h2_upper_master {βc Δ E : ℝ} {S ξp : ℝ → ℝ} {K : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hsum : FluctuationSumAbove S K βc)
    (htriv : ShellTrivialBound K βc) (hwin : WindowShellLaw K βc E)
    (hmid : MiddleShellBound K βc E) (hfar : TruncatedTailAbove K ξp βc)
    (hξ : LogUpper (fun t => ξp (βc + t)) (-nu E))
    {η : ℝ} (hη0 : 0 < η) (hην : η < nu E) (hηE : η < E - 1) (hη1 : η ≤ 1) :
    ∃ D₁ D₂ D₃ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ 0 ≤ D₃ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Summable (K (βc + t)) ∧
      S (βc + t) ≤ D₁ + D₂ * t ^ ((-nu E + η) * max (3 - 2 * E + 2 * η) 0) +
        D₃ * t ^ ((-nu E - η) * (3 + η) + (nu E - η) * (2 * E - 2 * η)) := by
  have hν := h2_nu_pos hdims
  have hE1 := h2_E_gt_one hdims
  obtain ⟨n₀, cw, hcw, Cw, hCw, hwinev⟩ := hwin η ⟨hη0, hην⟩ η hη0
  obtain ⟨Cm, hCm, hmidev⟩ := hmid η ⟨hη0, hην⟩ η hη0
  obtain ⟨Cf, hCf, hKt⟩ := hfar
  have hpos : ∀ t > 0, 0 < ξp (βc + t) := fun t ht => (hKt (βc + t) (by linarith)).1
  have hWs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 + η))) :=
    h2_weight_summable (by linarith)
  set W := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + η)) with hW
  have hW0 : 0 ≤ W := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  set p := 2 - 2 * E + η with hp
  set m := max (3 - 2 * E + 2 * η) 0 with hm
  have hp0 : p ≤ 0 := by linarith
  have hm0 : 0 ≤ m := le_max_right _ _
  have hpm : p + 1 + η ≤ m := by
    have := le_max_left (3 - 2 * E + 2 * η) 0
    linarith
  refine ⟨3 * W * (100 * ((n₀ + 1 : ℕ) : ℝ) ^ (3 + η) + 1),
    3 * W * (Cw * 2 ^ (-p) * 2 ^ m), 3 * W * (Cm * 2 ^ (3 + η)),
    by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [hwinev, hmidev, htriv, Ioo_mem_nhdsGT one_pos,
    h2_large (p := -nu E + η) (by linarith) 1, h2_large (p := -nu E - η) (by linarith) 5,
    h2_tail_coeff hξ hpos hη0 0 (D := Cf * 6144) (by positivity)]
    with t hwt hmt htt ht01 hx1 hL5 hcoef
  obtain ⟨ht0, ht1⟩ := ht01
  rw [Real.rpow_zero] at hcoef
  obtain ⟨hξ0, hKn⟩ := hKt (βc + t) (by linarith)
  obtain ⟨hK0, hS⟩ := hsum (βc + t) (by linarith)
  set x := t ^ (-nu E + η) with hx
  set L := t ^ (-nu E - η) with hL
  set T := t ^ ((nu E - η) * (2 * E - 2 * η)) with hT
  set A₄ := Cf * 6144 * ξp (βc + t) ^ 4 * Real.exp (-(L / ξp (βc + t)) / 4) with hA₄
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht0.le _
  have hT0 : 0 ≤ T := Real.rpow_nonneg ht0.le _
  have hL0 : 0 ≤ L := Real.rpow_nonneg ht0.le _
  have hA₄0 : 0 ≤ A₄ := by positivity
  set A₁ := 100 * ((n₀ + 1 : ℕ) : ℝ) ^ (3 + η) with hA₁
  set A₂ := Cw * 2 ^ (-p) * 2 ^ m * x ^ m with hA₂
  set A₃ := Cm * 2 ^ (3 + η) * L ^ (3 + η) * T with hA₃
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hA₃0 : 0 ≤ A₃ := by positivity
  have hpt : ∀ n : ℕ, K (βc + t) n ≤ (A₁ + A₂ + A₃ + A₄) * ((n : ℝ) + 1) ^ (-(1 + η)) := by
    intro n
    have hw0 : 0 ≤ ((n : ℝ) + 1) ^ (-(1 + η)) := Real.rpow_nonneg (by positivity) _
    have e : (A₁ + A₂ + A₃ + A₄) * ((n : ℝ) + 1) ^ (-(1 + η)) =
        A₁ * ((n : ℝ) + 1) ^ (-(1 + η)) + A₂ * ((n : ℝ) + 1) ^ (-(1 + η)) +
          A₃ * ((n : ℝ) + 1) ^ (-(1 + η)) + A₄ * ((n : ℝ) + 1) ^ (-(1 + η)) := by ring
    have p1 := mul_nonneg hA₁0 hw0
    have p2 := mul_nonneg hA₂0 hw0
    have p3 := mul_nonneg hA₃0 hw0
    have p4 := mul_nonneg hA₄0 hw0
    rw [e]
    by_cases h1 : n < n₀ + 1
    · have hk := (htt n).2
      have := h2_piece_small hη0.le (N := n₀ + 1) (n := n) (by omega)
      have : K (βc + t) n ≤ A₁ * ((n : ℝ) + 1) ^ (-(1 + η)) := by
        rw [hA₁, mul_assoc]
        linarith
      linarith
    by_cases h2 : (n : ℝ) ≤ x
    · have hk := (hwt n (by omega) h2).2.2
      have := h2_piece_window (η := η) (by omega : 1 ≤ n) h2 hp0 hpm hm0
      have : K (βc + t) n ≤ A₂ * ((n : ℝ) + 1) ^ (-(1 + η)) := by
        calc K (βc + t) n ≤ Cw * (n : ℝ) ^ (2 - 2 * E + η) := hk
          _ ≤ Cw * (2 ^ (-p) * 2 ^ m * x ^ m * ((n : ℝ) + 1) ^ (-(1 + η))) := by gcongr
          _ = A₂ * ((n : ℝ) + 1) ^ (-(1 + η)) := by rw [hA₂]; ring
      linarith
    by_cases h3 : (n : ℝ) < L
    · have hk := (hmt n (not_le.mp h2).le).2
      have := h2_piece_mid hη0.le (by linarith) h3
      have : K (βc + t) n ≤ A₃ * ((n : ℝ) + 1) ^ (-(1 + η)) := by
        calc K (βc + t) n ≤ Cm * (n : ℝ) ^ 2 * T := hk
          _ ≤ Cm * (2 ^ (3 + η) * L ^ (3 + η) * ((n : ℝ) + 1) ^ (-(1 + η))) * T := by gcongr
          _ = A₃ * ((n : ℝ) + 1) ^ (-(1 + η)) := by rw [hA₃]; ring
      linarith
    · have := h2_tail_pointwise (s := 1 + η) hCf hξ0 hL5 (by linarith)
        (fun j hj => (hKn j hj).2) n (not_lt.mp h3)
      linarith
  have hsm := hWs.mul_left (A₁ + A₂ + A₃ + A₄)
  have hKs : Summable (K (βc + t)) := Summable.of_nonneg_of_le hK0 hpt hsm
  refine ⟨hKs, ?_⟩
  have htsum := hKs.tsum_le_tsum hpt hsm
  rw [tsum_mul_left] at htsum
  have hxm : x ^ m = t ^ ((-nu E + η) * m) := by rw [hx, ← Real.rpow_mul ht0.le]
  have hLT : L ^ (3 + η) * T = t ^ ((-nu E - η) * (3 + η) + (nu E - η) * (2 * E - 2 * η)) := by
    rw [hL, hT, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
  have hA4 : A₄ ≤ 1 := hcoef
  rw [hS]
  calc 3 * ∑' n, K (βc + t) n ≤ 3 * ((A₁ + A₂ + A₃ + A₄) * W) := by linarith
    _ = 3 * W * (A₁ + A₄) + 3 * W * (Cw * 2 ^ (-p) * 2 ^ m) * x ^ m +
          3 * W * (Cm * 2 ^ (3 + η)) * (L ^ (3 + η) * T) := by rw [hA₂, hA₃]; ring
    _ ≤ 3 * W * (A₁ + 1) + 3 * W * (Cw * 2 ^ (-p) * 2 ^ m) * x ^ m +
          3 * W * (Cm * 2 ^ (3 + η)) * (L ^ (3 + η) * T) := by gcongr
    _ = 3 * W * (100 * ((n₀ + 1 : ℕ) : ℝ) ^ (3 + η) + 1) +
          3 * W * (Cw * 2 ^ (-p) * 2 ^ m) * t ^ ((-nu E + η) * m) +
          3 * W * (Cm * 2 ^ (3 + η)) *
            t ^ ((-nu E - η) * (3 + η) + (nu E - η) * (2 * E - 2 * η)) := by
        rw [hxm, hLT]

/-- The shell sums at `β_c + t` are summable for all small `t > 0`. -/
theorem h2_summable {βc Δ E : ℝ} {S ξp : ℝ → ℝ} {K : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hsum : FluctuationSumAbove S K βc)
    (htriv : ShellTrivialBound K βc) (hwin : WindowShellLaw K βc E)
    (hmid : MiddleShellBound K βc E) (hfar : TruncatedTailAbove K ξp βc)
    (hξ : LogUpper (fun t => ξp (βc + t)) (-nu E)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (K (βc + t)) := by
  have hν := h2_nu_pos hdims
  have hE1 := h2_E_gt_one hdims
  obtain ⟨η, hη0, hη1, hη2, hη3, -⟩ :=
    h2_exists_small4 hν (by linarith : (0 : ℝ) < E - 1) one_pos one_pos
  obtain ⟨D₁, D₂, D₃, -, -, -, hev⟩ :=
    h2_upper_master hdims hsum htriv hwin hmid hfar hξ hη0 hη1 hη2 hη3.le
  filter_upwards [hev] with t ht using ht.1

/-- The diagonal lower bound: `S⁺(β_c + t) ≥ 3c` for all small `t > 0`. -/
theorem h2_diag {βc : ℝ} {S : ℝ → ℝ} {K : ℝ → ℕ → ℝ} (hsum : FluctuationSumAbove S K βc)
    (hdiag : DiagonalLower K βc) (hsm : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (K (βc + t))) :
    ∃ c > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), c ≤ S (βc + t) := by
  obtain ⟨c, hc, hev⟩ := hdiag
  refine ⟨3 * c, by positivity, ?_⟩
  filter_upwards [hev, hsm, self_mem_nhdsWithin] with t ht hst ht0
  have ht0' : (0 : ℝ) < t := ht0
  obtain ⟨hK0, hS⟩ := hsum (βc + t) (by linarith)
  have h := hst.le_tsum 0 (fun j _ => hK0 j)
  rw [hS]
  linarith [ht.2]

/-- The window lower bound: summing the window law over the block `⌊x/2⌋ ≤ n < 2⌊x/2⌋`,
`x = t ^ (-ν + η)`, gives `S⁺(β_c + t) ≥ c t ^ ((-ν + η)(3 - 2E - η))`. -/
theorem h2_lower_window {βc Δ E : ℝ} {S : ℝ → ℝ} {K : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hsum : FluctuationSumAbove S K βc)
    (hwin : WindowShellLaw K βc E) (hsm : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (K (βc + t)))
    {η : ℝ} (hη0 : 0 < η) (hην : η < nu E) :
    ∃ c > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ^ ((-nu E + η) * (3 - 2 * E - η)) ≤ S (βc + t) := by
  have hE1 := h2_E_gt_one hdims
  obtain ⟨n₀, cw, hcw, Cw, hCw, hwinev⟩ := hwin η ⟨hη0, hην⟩ η hη0
  refine ⟨3 * cw / 4, by positivity, ?_⟩
  filter_upwards [hwinev, hsm, Ioo_mem_nhdsGT one_pos,
    h2_large (p := -nu E + η) (by linarith) (4 * ((n₀ : ℝ) + 1))] with t hwt hst ht01 hx
  obtain ⟨ht0, ht1⟩ := ht01
  obtain ⟨hK0, hS⟩ := hsum (βc + t) (by linarith)
  set x := t ^ (-nu E + η) with hxdef
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg n₀
  have hx0 : 0 < x := by linarith
  set m := ⌊x / 2⌋₊ with hmdef
  have hm1 : x / 2 - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one (x / 2)
    linarith
  have hm2 : (m : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have hmn : (n₀ : ℝ) + 1 ≤ m := by linarith
  have hmx : x / 4 ≤ (m : ℝ) := by linarith
  set p := 2 - 2 * E - η with hp
  have hp0 : p ≤ 0 := by linarith
  have hterm : ∀ n ∈ Finset.Ico m (2 * m), cw * x ^ p ≤ K (βc + t) n := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn1 : (m : ℝ) ≤ n := by exact_mod_cast hn.1
    have hn2 : (n : ℝ) ≤ x := by
      have : (n : ℝ) < 2 * m := by exact_mod_cast hn.2
      linarith
    have hn0' : n₀ ≤ n := by
      have : (n₀ : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hnpos : (0 : ℝ) < n := by linarith
    have h := ((hwt n hn0' hn2).2).1
    calc cw * x ^ p ≤ cw * (n : ℝ) ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hnpos hn2 hp0) hcw.le
      _ ≤ K (βc + t) n := h
  have hcard : (Finset.Ico m (2 * m)).card = m := by
    rw [Nat.card_Ico]
    omega
  have hsumF : (m : ℝ) * (cw * x ^ p) ≤ ∑ n ∈ Finset.Ico m (2 * m), K (βc + t) n := by
    have := Finset.card_nsmul_le_sum (Finset.Ico m (2 * m)) (K (βc + t)) (cw * x ^ p) hterm
    rw [hcard, nsmul_eq_mul] at this
    exact this
  have hle : ∑ n ∈ Finset.Ico m (2 * m), K (βc + t) n ≤ ∑' n, K (βc + t) n :=
    hst.sum_le_tsum _ (fun n _ => hK0 n)
  have hxp : x * x ^ p = t ^ ((-nu E + η) * (3 - 2 * E - η)) := by
    rw [mul_comm, ← Real.rpow_add_one hx0.ne', hxdef, ← Real.rpow_mul ht0.le]
    congr 1
    ring
  have hxp0 : 0 ≤ cw * x ^ p := by positivity
  rw [hS]
  calc 3 * cw / 4 * t ^ ((-nu E + η) * (3 - 2 * E - η)) = 3 * ((x / 4) * (cw * x ^ p)) := by
        rw [← hxp]
        ring
    _ ≤ 3 * ((m : ℝ) * (cw * x ^ p)) := by gcongr
    _ ≤ 3 * ∑' n, K (βc + t) n := by linarith

/-! ## Theorem 2.1(ii): the exponents -/

/-- `S⁺(β_c + t) ≥ t ^ (-α + o(1))`: the diagonal term if `α = 0`, the window otherwise. -/
theorem h2_S_lower {βc Δ E : ℝ} {S : ℝ → ℝ} {K : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hsum : FluctuationSumAbove S K βc)
    (hdiag : DiagonalLower K βc) (hwin : WindowShellLaw K βc E)
    (hsm : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (K (βc + t))) :
    LogLower (fun t => S (βc + t)) (-alphaExp E) := by
  intro ε₀ hε₀
  have hν := h2_nu_pos hdims
  have hE1 := h2_E_gt_one hdims
  have h3 := h2_nu_mul_three_sub hdims
  rcases le_or_gt (2 - 3 * nu E) 0 with hα | hα
  · have hα0 : alphaExp E = 0 := max_eq_right hα
    obtain ⟨c, hc, hev⟩ := h2_diag hsum hdiag hsm
    filter_upwards [hev, h2_absorb (a := ε₀) (b := 0) hε₀ (1 / c)] with t ht hab
    rw [Real.rpow_zero] at hab
    show t ^ (-alphaExp E + ε₀) ≤ S (βc + t)
    rw [hα0, neg_zero, zero_add]
    have : t ^ ε₀ = c * (1 / c * t ^ ε₀) := by field_simp
    rw [this]
    calc c * (1 / c * t ^ ε₀) ≤ c * 1 := by gcongr
      _ ≤ S (βc + t) := by linarith
  · have hα0 : alphaExp E = 2 - 3 * nu E := max_eq_left hα.le
    obtain ⟨η, hη0, hη1, -, hη3, -⟩ := h2_exists_small4 hν (by linarith : (0 : ℝ) < E - 1)
      (div_pos hε₀ (by positivity : (0 : ℝ) < nu E + 1)) one_pos
    have hηa : η * (nu E + 1) < ε₀ := (lt_div_iff₀ (by positivity)).1 hη3
    obtain ⟨c, hc, hev⟩ := h2_lower_window hdims hsum hwin hsm hη0 hη1
    have hexp : (-nu E + η) * (3 - 2 * E - η) < -alphaExp E + ε₀ := by
      rw [hα0]
      nlinarith [mul_pos hη0 (sub_pos.2 hE1), sq_nonneg η]
    filter_upwards [hev, h2_absorb hexp (1 / c)] with t ht hab
    show t ^ (-alphaExp E + ε₀) ≤ S (βc + t)
    have : t ^ (-alphaExp E + ε₀) = c * (1 / c * t ^ (-alphaExp E + ε₀)) := by field_simp
    rw [this]
    calc c * (1 / c * t ^ (-alphaExp E + ε₀)) ≤ c * t ^ ((-nu E + η) * (3 - 2 * E - η)) := by
          gcongr
      _ ≤ S (βc + t) := ht

/-- `S⁺(β_c + t) ≤ t ^ (-α - o(1))`, from the four-range bound. -/
theorem h2_S_upper {βc Δ E : ℝ} {S ξp : ℝ → ℝ} {K : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hsum : FluctuationSumAbove S K βc)
    (htriv : ShellTrivialBound K βc) (hwin : WindowShellLaw K βc E)
    (hmid : MiddleShellBound K βc E) (hfar : TruncatedTailAbove K ξp βc)
    (hξ : LogUpper (fun t => ξp (βc + t)) (-nu E)) :
    LogUpper (fun t => S (βc + t)) (-alphaExp E) := by
  intro ε₀ hε₀
  have hν := h2_nu_pos hdims
  have hE1 := h2_E_gt_one hdims
  have h3 := h2_nu_mul_three_sub hdims
  have ha := @h2_alpha_ge E
  have ha0 := @h2_alpha_nonneg E
  obtain ⟨η, hη0, hη1, hη2, hη3, hη4⟩ := h2_exists_small4 hν (by linarith : (0 : ℝ) < E - 1)
    one_pos (div_pos hε₀ (by positivity : (0 : ℝ) < 3 * nu E + 3 + 2 * E))
  have hηa : η * (3 * nu E + 3 + 2 * E) < ε₀ := (lt_div_iff₀ (by positivity)).1 hη4
  obtain ⟨D₁, D₂, D₃, hD₁, hD₂, hD₃, hev⟩ :=
    h2_upper_master hdims hsum htriv hwin hmid hfar hξ hη0 hη1 hη2 hη3.le
  have hmax := h2_nu_mul_max_le hdims (x := 2 * η) (by linarith)
  have hm0 : 0 ≤ max (3 - 2 * E + 2 * η) 0 := le_max_right _ _
  have he0 : -alphaExp E - ε₀ < 0 := by linarith
  have he2 : -alphaExp E - ε₀ < (-nu E + η) * max (3 - 2 * E + 2 * η) 0 := by
    nlinarith [mul_nonneg hη0.le hm0, mul_pos hη0 hν, mul_pos hη0 (by linarith : (0 : ℝ) < E)]
  have he3 : -alphaExp E - ε₀ < (-nu E - η) * (3 + η) + (nu E - η) * (2 * E - 2 * η) := by
    nlinarith [sq_nonneg η]
  filter_upwards [hev, h2_absorb he0 (3 * D₁), h2_absorb he2 (3 * D₂), h2_absorb he3 (3 * D₃)]
    with t ht h1 h2 h3'
  rw [Real.rpow_zero] at h1
  show S (βc + t) ≤ t ^ (-alphaExp E - ε₀)
  linarith [ht.2]

/-- If `E > 3/2`, `S⁺(β_c + t)` stays between two positive constants. -/
theorem h2_bounded {βc Δ E : ℝ} {S ξp : ℝ → ℝ} {K : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hsum : FluctuationSumAbove S K βc)
    (htriv : ShellTrivialBound K βc) (hdiag : DiagonalLower K βc)
    (hwin : WindowShellLaw K βc E) (hmid : MiddleShellBound K βc E)
    (hfar : TruncatedTailAbove K ξp βc) (hξ : LogUpper (fun t => ξp (βc + t)) (-nu E))
    (hE : 3 / 2 < E) :
    BoundedAboveBelow (fun t => S (βc + t)) := by
  have hν := h2_nu_pos hdims
  have hE1 := h2_E_gt_one hdims
  have h3 := h2_nu_mul_three_sub hdims
  have hpos3 : 0 < 3 * nu E - 2 := by nlinarith [mul_pos hν (by linarith : (0 : ℝ) < 2 * E - 3)]
  obtain ⟨η, hη0, hη1, hη2, hη3, hη4⟩ := h2_exists_small4 hν (by linarith : (0 : ℝ) < E - 1)
    (lt_min one_pos (by linarith : (0 : ℝ) < (2 * E - 3) / 2))
    (div_pos hpos3 (by positivity : (0 : ℝ) < 3 * nu E + 3 + 2 * E))
  have hη5 : η < 1 := lt_of_lt_of_le hη3 (min_le_left _ _)
  have hη6 : η < (2 * E - 3) / 2 := lt_of_lt_of_le hη3 (min_le_right _ _)
  have hηa : η * (3 * nu E + 3 + 2 * E) < 3 * nu E - 2 := (lt_div_iff₀ (by positivity)).1 hη4
  obtain ⟨D₁, D₂, D₃, hD₁, hD₂, hD₃, hev⟩ :=
    h2_upper_master hdims hsum htriv hwin hmid hfar hξ hη0 hη1 hη2 hη5.le
  have hm : max (3 - 2 * E + 2 * η) 0 = 0 := max_eq_right (by linarith)
  have he3 : 0 ≤ (-nu E - η) * (3 + η) + (nu E - η) * (2 * E - 2 * η) := by
    nlinarith [sq_nonneg η]
  obtain ⟨c, hc, hdev⟩ :=
    h2_diag hsum hdiag (h2_summable hdims hsum htriv hwin hmid hfar hξ)
  refine ⟨c, hc, D₁ + D₂ + D₃ + 1, by positivity, ?_⟩
  filter_upwards [hev, hdev, Ioo_mem_nhdsGT one_pos] with t ht htc ht01
  obtain ⟨ht0, ht1⟩ := ht01
  refine ⟨htc, ?_⟩
  have hT : t ^ ((-nu E - η) * (3 + η) + (nu E - η) * (2 * E - 2 * η)) ≤ 1 :=
    Real.rpow_le_one ht0.le ht1.le he3
  have hS := ht.2
  rw [hm, mul_zero, Real.rpow_zero] at hS
  nlinarith [mul_le_mul_of_nonneg_left hT hD₃]

/-- The energy increment from below: by the integration inequality on `[β_c, β_c + t]` and the
pointwise lower bound on `(β_c + t/2, β_c + t]`, `u(β_c + t) - u(β_c) ≥ t ^ (1 - α + o(1))`. -/
theorem h2_energy_lower {βc E : ℝ} {S u : ℝ → ℝ} (hfatou : EnergyFatouAbove u S βc)
    (hS : LogLower (fun t => S (βc + t)) (-alphaExp E)) :
    LogLower (fun t => u (βc + t) - u βc) (1 - alphaExp E) := by
  intro ε₀ hε₀
  set q := -alphaExp E + ε₀ / 2 with hq
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > (0 : ℝ), ∀ s ∈ Set.Ioo (0 : ℝ) δ, s ^ q ≤ S (βc + s) := by
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hS (ε₀ / 2) (half_pos hε₀))
    exact ⟨δ, hδ, fun s hs => hsub hs⟩
  set k := min 1 ((2 : ℝ) ^ (-q)) with hk
  have hk0 : 0 < k := lt_min one_pos (Real.rpow_pos_of_pos two_pos _)
  filter_upwards [Ioo_mem_nhdsGT hδ,
    h2_absorb (a := 1 - alphaExp E + ε₀) (b := 1 + q) (by linarith) (6 / k)] with t htδ hab
  obtain ⟨ht0, htδ'⟩ := htδ
  have hpt : ∀ s ∈ Set.Ioc (t / 2) t, k * t ^ q ≤ s ^ q := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := hs
    have hs0 : 0 < s := by linarith
    have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht0 _
    rcases le_total 0 q with hq0 | hq0
    · have h1 : (t / 2) ^ q ≤ s ^ q := Real.rpow_le_rpow (by positivity) hs1.le hq0
      have h2 : (t / 2) ^ q = (2 : ℝ) ^ (-q) * t ^ q := by
        rw [Real.div_rpow ht0.le (by norm_num), Real.rpow_neg (by norm_num)]
        ring
      calc k * t ^ q ≤ (2 : ℝ) ^ (-q) * t ^ q := by gcongr; exact min_le_right _ _
        _ ≤ s ^ q := by rw [← h2]; exact h1
    · have h1 : t ^ q ≤ s ^ q := Real.rpow_le_rpow_of_nonpos hs0 hs2 hq0
      calc k * t ^ q ≤ 1 * t ^ q := by gcongr; exact min_le_left _ _
        _ ≤ s ^ q := by linarith
  have hF := hfatou βc (βc + t) le_rfl (by linarith)
  have hsub : Set.Ioc (βc + t / 2) (βc + t) ⊆ Set.Ioc βc (βc + t) :=
    Set.Ioc_subset_Ioc (by linarith) le_rfl
  have hint : ENNReal.ofReal (k * t ^ q) * ENNReal.ofReal (t / 2) ≤
      ∫⁻ s in Set.Ioc βc (βc + t), ENNReal.ofReal (S s) := by
    calc ENNReal.ofReal (k * t ^ q) * ENNReal.ofReal (t / 2)
        = ∫⁻ _ in Set.Ioc (βc + t / 2) (βc + t), ENNReal.ofReal (k * t ^ q) := by
          rw [setLIntegral_const, Real.volume_Ioc]
          congr 2
          ring
      _ ≤ ∫⁻ s in Set.Ioc (βc + t / 2) (βc + t), ENNReal.ofReal (S s) := by
          apply lintegral_mono_ae
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall (fun s hs => ?_)
          apply ENNReal.ofReal_le_ofReal
          have hs' : s - βc ∈ Set.Ioc (t / 2) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have h1 := hpt (s - βc) hs'
          have h2 := hδS (s - βc) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
          rw [show βc + (s - βc) = s by ring] at h2
          linarith
      _ ≤ ∫⁻ s in Set.Ioc βc (βc + t), ENNReal.ofReal (S s) := lintegral_mono_set hsub
  have hfin : ENNReal.ofReal (k * t ^ q * (t / 2)) ≤
      ENNReal.ofReal (3 * (u (βc + t) - u βc)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact hint.trans hF
  have hpos : 0 < k * t ^ q * (t / 2) := by positivity
  have hreal : k * t ^ q * (t / 2) ≤ 3 * (u (βc + t) - u βc) := by
    rcases ENNReal.ofReal_le_ofReal_iff'.1 hfin with h | h
    · exact h
    · linarith
  have htq : t ^ (1 + q) = t * t ^ q := by rw [Real.rpow_add ht0, Real.rpow_one]
  show t ^ (1 - alphaExp E + ε₀) ≤ u (βc + t) - u βc
  have h6 : t ^ (1 - alphaExp E + ε₀) = (k / 6) * ((6 / k) * t ^ (1 - alphaExp E + ε₀)) := by
    field_simp
  rw [h6]
  calc (k / 6) * ((6 / k) * t ^ (1 - alphaExp E + ε₀)) ≤ (k / 6) * t ^ (1 + q) := by gcongr
    _ = (k * t ^ q * (t / 2)) / 3 := by rw [htq]; ring
    _ ≤ u (βc + t) - u βc := by linarith

/-- Theorem 2.1(ii), with the correlation-length bound `ξ'(β_c + t) ≤ t ^ (-ν - o(1))` taken as a
hypothesis: `S⁺(β_c + t) = t ^ (-α + o(1))`, `u(β_c + t) - u(β_c) = t ^ (1 - α + o(1))`, the bonds
at distance at least `t ^ (-ν - b)` contribute less than every power of `t`, and `S⁺` stays
bounded above and below by positive constants if `E > 3/2`. -/
theorem thm_2_1_ii_of {βc Δ E : ℝ} {S u ξp : ℝ → ℝ} {K : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hsum : FluctuationSumAbove S K βc) (htriv : ShellTrivialBound K βc)
    (hdiag : DiagonalLower K βc) (hwin : WindowShellLaw K βc E) (hmid : MiddleShellBound K βc E)
    (hfar : TruncatedTailAbove K ξp βc) (hξ : LogUpper (fun t => ξp (βc + t)) (-nu E))
    (hfatou : EnergyFatouAbove u S βc) (hex : EnergyExcessSplit u βc E) :
    LogExp (fun t => S (βc + t)) (-alphaExp E) ∧
      LogExp (fun t => u (βc + t) - u βc) (1 - alphaExp E) ∧
      (∀ b > 0, SuperPolySmall
        (fun t => 3 * ∑' n : ℕ, if t ^ (-nu E - b) ≤ (n : ℝ) then K (βc + t) n else 0)) ∧
      (3 / 2 < E → BoundedAboveBelow (fun t => S (βc + t))) := by
  have hsm := h2_summable hdims hsum htriv hwin hmid hfar hξ
  have hlow := h2_S_lower hdims hsum hdiag hwin hsm
  exact ⟨⟨hlow, h2_S_upper hdims hsum htriv hwin hmid hfar hξ⟩,
    ⟨h2_energy_lower hfatou hlow, prop_2_7_proof hdims hex⟩,
    lemma_3_3_tail_proof hdims hfar hξ,
    fun hE => h2_bounded hdims hsum htriv hdiag hwin hmid hfar hξ hE⟩

end IsingScalingLaws
