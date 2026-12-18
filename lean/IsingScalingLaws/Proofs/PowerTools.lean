-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Defs.Hypotheses
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Calculus of logarithmic critical exponents

Use the logarithmic quotient for multiplication and composition, and the two
one-sided power envelopes for comparison. All positivity is eventual.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem small_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t :=
  self_mem_nhdsWithin

theorem small_lt_one : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
  eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)

theorem LogExp.pos (hf : LogExp f a) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  filter_upwards [small_pos, hf.1 1 one_pos] with t ht h
  exact (Real.rpow_pos_of_pos ht _).trans_le h

theorem LogExp.iff_log : LogExp f a ↔
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t) ∧
    Tendsto (fun t => Real.log (f t) / Real.log t) (𝓝[>] 0) (𝓝 a) := by
  constructor
  · intro hf
    refine ⟨hf.pos, tendsto_order.mpr ⟨?_, ?_⟩⟩
    · intro l hl
      filter_upwards [small_pos, small_lt_one, hf.pos, hf.2 ((a-l)/2) (by linarith)]
        with t ht h1 hp hu
      have hn := Real.log_neg ht h1
      have hu' := Real.log_le_log hp hu
      rw [Real.log_rpow ht] at hu'
      exact (lt_div_iff_of_neg hn).mpr (hu'.trans_lt (mul_lt_mul_of_neg_right (by linarith) hn))
    · intro l hl
      filter_upwards [small_pos, small_lt_one, hf.1 ((l-a)/2) (by linarith)] with t ht h1 hlower
      have hn := Real.log_neg ht h1
      have hl' := Real.log_le_log (Real.rpow_pos_of_pos ht _) hlower
      rw [Real.log_rpow ht] at hl'
      exact (div_lt_iff_of_neg hn).mpr ((mul_lt_mul_of_neg_right (by linarith) hn).trans_le hl')
  · rintro ⟨hp, h⟩
    constructor
    · intro ε hε
      filter_upwards [small_pos, small_lt_one, hp, h.eventually_lt_const (show a < a + ε by linarith)]
        with t ht h1 hft hl
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos ht _) hft, Real.log_rpow ht]
      exact ((div_lt_iff_of_neg (Real.log_neg ht h1)).mp hl).le
    · intro ε hε
      filter_upwards [small_pos, small_lt_one, hp, h.eventually_const_lt (show a - ε < a by linarith)]
        with t ht h1 hft hl
      rw [← Real.log_le_log_iff hft (Real.rpow_pos_of_pos ht _), Real.log_rpow ht]
      exact ((lt_div_iff_of_neg (Real.log_neg ht h1)).mp hl).le

theorem LogExp.log (hf : LogExp f a) :
    Tendsto (fun t => Real.log (f t) / Real.log t) (𝓝[>] 0) (𝓝 a) :=
  (LogExp.iff_log.mp hf).2

theorem LogExp.const {c : ℝ} (hc : 0 < c) : LogExp (fun _ => c) 0 :=
  LogExp.iff_log.mpr ⟨Eventually.of_forall fun _ => hc,
    Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log c)⟩

theorem LogExp.id : LogExp (fun t => t) 1 := by
  refine LogExp.iff_log.mpr ⟨small_pos, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [small_pos, small_lt_one] with t ht h1
  exact (div_self (Real.log_neg ht h1).ne).symm

theorem LogExp.mul (hf : LogExp f a) (hg : LogExp g b) :
    LogExp (fun t => f t * g t) (a + b) := by
  refine LogExp.iff_log.mpr ⟨?_, (hf.log.add hg.log).congr' ?_⟩
  · filter_upwards [hf.pos, hg.pos] with t ht hu using mul_pos ht hu
  · filter_upwards [hf.pos, hg.pos] with t ht hu
    rw [Real.log_mul ht.ne' hu.ne', add_div]

theorem LogExp.div (hf : LogExp f a) (hg : LogExp g b) :
    LogExp (fun t => f t / g t) (a - b) := by
  refine LogExp.iff_log.mpr ⟨?_, (hf.log.sub hg.log).congr' ?_⟩
  · filter_upwards [hf.pos, hg.pos] with t ht hu using div_pos ht hu
  · filter_upwards [hf.pos, hg.pos] with t ht hu
    rw [Real.log_div ht.ne' hu.ne', sub_div]

theorem LogExp.rpow (hf : LogExp f a) (c : ℝ) :
    LogExp (fun t => f t ^ c) (a * c) := by
  refine LogExp.iff_log.mpr ⟨?_, (hf.log.mul_const c).congr' ?_⟩
  · filter_upwards [hf.pos] with t ht using Real.rpow_pos_of_pos ht _
  · filter_upwards [hf.pos] with t ht
    rw [Real.log_rpow ht]
    ring

theorem LogExp.pow (hf : LogExp f a) (n : ℕ) :
    LogExp (fun t => f t ^ n) (a * n) := by
  simpa only [Real.rpow_natCast] using hf.rpow (n : ℝ)

theorem LogLower.of_eventually_le (hf : LogLower f a)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t) : LogLower g a := by
  intro ε hε
  filter_upwards [hf ε hε, hle] with t h k using h.trans k

theorem LogUpper.of_eventually_le (hf : LogUpper f a)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ f t) : LogUpper g a := by
  intro ε hε
  filter_upwards [hf ε hε, hle] with t h k using k.trans h

theorem LogExp.tendsto_atTop (hf : LogExp f a) (ha : a < 0) :
    Tendsto f (𝓝[>] 0) atTop := by
  refine Filter.tendsto_atTop.2 fun x => ?_
  have he : a + -a/2 < 0 := by linarith
  filter_upwards [hf.1 (-a/2) (by linarith),
    (tendsto_rpow_neg_nhdsGT_zero he).eventually (eventually_ge_atTop x)] with t h k
  exact k.trans h

theorem LogExp.floor (hf : LogExp f a) (ha : a < 0) :
    LogExp (fun t => (⌊f t⌋₊ : ℝ)) a := by
  refine ⟨?_, hf.2.of_eventually_le ?_⟩
  · have hh : LogExp (fun t => f t / 2) a := by
      simpa only [sub_zero] using hf.div (LogExp.const (show (0 : ℝ) < 2 by norm_num))
    apply hh.1.of_eventually_le
    filter_upwards [(hf.tendsto_atTop ha).eventually (eventually_ge_atTop 2)] with t ht
    linarith [Nat.lt_floor_add_one (f t)]
  · filter_upwards [hf.pos] with t ht using Nat.floor_le ht.le

theorem LogExp.comp (hf : LogExp f a) (hg : LogExp g b)
    (hg0 : Tendsto g (𝓝[>] 0) (𝓝[>] 0)) :
    LogExp (fun t => f (g t)) (a * b) := by
  refine LogExp.iff_log.mpr ⟨hg0.eventually hf.pos, ((hf.log.comp hg0).mul hg.log).congr' ?_⟩
  filter_upwards [hg.pos, hg0.eventually small_lt_one] with t h0 h1
  exact div_mul_div_cancel₀ (Real.log_neg h0 h1).ne

theorem PowerDecay.comp {A : ℕ → ℝ} {p : ℝ} {r : ℝ → ℕ} (hA : PowerDecay A p)
    (hr : LogExp (fun t => (r t : ℝ)) a) (ha : a < 0) :
    LogExp (fun t => A (r t)) (a * -p) := by
  have ht : Tendsto r (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [(hr.tendsto_atTop ha).eventually (eventually_ge_atTop (k : ℝ))] with t h
    exact_mod_cast h
  have hlarge := (hr.tendsto_atTop ha).eventually (eventually_gt_atTop (1 : ℝ))
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < A (r t) := by
    filter_upwards [ht.eventually (hA 1 one_pos), hr.pos] with t h hrt
    exact (Real.rpow_pos_of_pos hrt _).trans_le h.1
  have hl : Tendsto (fun t => Real.log (A (r t)) / Real.log (r t : ℝ))
      (𝓝[>] 0) (𝓝 (-p)) := by
    apply tendsto_order.mpr
    constructor
    · intro l h
      filter_upwards [hlarge, ht.eventually (hA ((-p-l)/2) (by linarith))] with t ht' hA'
      have hpos := Real.log_pos ht'
      have hle := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans ht') _) hA'.1
      rw [Real.log_rpow (zero_lt_one.trans ht')] at hle
      exact (lt_div_iff₀ hpos).mpr ((mul_lt_mul_of_pos_right (by linarith) hpos).trans_le hle)
    · intro u h
      filter_upwards [hlarge, hp, ht.eventually (hA ((u+p)/2) (by linarith))] with t ht' h' hA'
      have hpos := Real.log_pos ht'
      have hle := Real.log_le_log h' hA'.2
      rw [Real.log_rpow (zero_lt_one.trans ht')] at hle
      exact (div_lt_iff₀ hpos).mpr (hle.trans_lt (mul_lt_mul_of_pos_right (by linarith) hpos))
  rw [mul_comm]
  refine LogExp.iff_log.mpr ⟨hp, (hl.mul hr.log).congr' ?_⟩
  filter_upwards [hlarge] with t ht'
  exact div_mul_div_cancel₀ (Real.log_pos ht').ne'

theorem logExp_window {E κ : ℝ} (hκ : κ < nu E) :
    LogExp (fun t => (windowRadius E κ t : ℝ)) (-nu E + κ) := by
  have hr : LogExp (fun t => t ^ (-nu E + κ)) (-nu E + κ) := by
    simpa only [one_mul] using LogExp.id.rpow (-nu E + κ)
  exact hr.floor (by linarith)

theorem LogUpper.le_of_lower (hu : LogUpper f a) (hl : LogLower f b) : a ≤ b := by
  by_contra! h
  obtain ⟨t, ht, h1, hlt, hut⟩ := (small_pos.and (small_lt_one.and
    ((hl ((a-b)/3) (by linarith)).and (hu ((a-b)/3) (by linarith))))).exists
  exact (Real.rpow_lt_rpow_of_exponent_gt ht h1 (by linarith : b + (a-b)/3 < a - (a-b)/3)).not_ge
    (hlt.trans hut)

end IsingScalingLaws
