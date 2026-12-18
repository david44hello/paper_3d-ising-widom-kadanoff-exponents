-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Proofs.HeatingModels
public import IsingScalingLaws.Proofs.Tension
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Examples for the consistency of the hypotheses

These are abstract observables. No realization as an Ising model is
claimed. All examples use βc = 0, Δ = 2/3 and E = 5/3, hence ν = 3/4
and βmag = 1/2. The axial example cuts off at the integer part of the
length. A single positive summand at that distance controls the tail.
For the heat example the shell weight is a truncated summable power
law, with the remaining mass assigned to the diagonal.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

namespace PowerExample
noncomputable section

def spin : ℝ := 2 / 3
def energy : ℝ := 5 / 3
def avg (n : ℕ) : ℝ := (n : ℝ) ^ (-(2 * spin))
def mag (β : ℝ) : ℝ := (β - 0) ^ betaMag spin energy
def length (β : ℝ) : ℝ := max 1 (β ^ (-nu energy))
def radius (β : ℝ) : ℕ := ⌊length β⌋₊
def axial (β : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else if n ≤ radius β then Real.exp (-1) else 0
def box (β : ℝ) (R : ℕ) : ℝ :=
  Real.exp (-1) * (min R (radius β) : ℕ) ^ (3 - 2 * spin)
def sus (β : ℝ) : ℝ := Real.exp (-1) * (radius β : ℝ) ^ (3 - 2 * spin)

theorem dims : CriticalDims spin energy := by norm_num [CriticalDims, spin, energy]
theorem nu_eq : nu energy = 3 / 4 := by norm_num [energy, nu]
theorem mag_eq : betaMag spin energy = 1 / 2 := by
  norm_num [betaMag, nu_eq, spin]

theorem avg_decay : CriticalAverageDecay avg spin := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Real.rpow_le_rpow_of_exponent_le hn' (by linarith),
    Real.rpow_le_rpow_of_exponent_le hn' (by linarith)⟩

theorem mag_basic : MagnetizationBasic mag 0 := by
  constructor
  · intro x hx y _ hxy
    exact Real.rpow_le_rpow (sub_nonneg.mpr (Set.mem_Ioi.mp hx).le)
      (sub_le_sub_right hxy _) (by rw [mag_eq]; norm_num)
  · exact fun β hβ => Real.rpow_pos_of_pos (sub_pos.mpr hβ) _

theorem mag_exp : MagnetizationExponent mag 0 spin energy := by
  unfold MagnetizationExponent mag
  simpa only [zero_add, sub_zero, one_mul] using LogExp.id.rpow (betaMag spin energy)

theorem axial_bound : AxialMoment axial length 0 := by
  intro β _
  have hℓ : 0 < length β := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨hℓ, by simp [axial], ?_⟩
  intro n
  by_cases h : n = 0
  · simp [h, axial]
  rw [show axial β 0 = 1 by simp [axial], one_mul]
  by_cases hn : n ≤ radius β
  · rw [show axial β n = Real.exp (-1) by simp [axial, h, hn]]
    have hr : (n : ℝ) ≤ length β :=
      (Nat.cast_le.mpr hn).trans (Nat.floor_le hℓ.le)
    exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ((le_div_iff₀ hℓ).mpr (by linarith))⟩
  · simp [axial, h, hn, (Real.exp_pos _).le]

theorem length_upper : LogUpper (fun t => length (0 + t)) (-nu energy) := by
  intro ε hε
  filter_upwards [small_pos, small_lt_one] with t ht h1
  rw [zero_add, length]
  refine max_le ?_ (Real.rpow_le_rpow_of_exponent_ge ht h1.le (by linarith))
  rw [← Real.rpow_zero t]
  exact Real.rpow_le_rpow_of_exponent_ge ht h1.le (by linarith [nu_eq])

theorem window {a : ℝ} (ha : 0 < a) (hu : a < nu energy) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 ≤ windowRadius energy a t ∧
      windowRadius energy a t ≤ radius t := by
  filter_upwards [small_pos, small_lt_one, (logExp_window hu).pos] with t ht h1 hr
  have hr' : 0 < windowRadius energy a t := by exact_mod_cast hr
  exact ⟨hr', Nat.floor_mono ((Real.rpow_le_rpow_of_exponent_ge ht h1.le
    (show -nu energy ≤ -nu energy + a by linarith)).trans (le_max_right _ _))⟩

theorem window_axial : WindowAxialLower axial avg 0 energy := by
  refine ⟨nu energy, by rw [nu_eq]; norm_num, ?_⟩
  intro a ha
  refine ⟨Real.exp (-1), Real.exp_pos _, ?_⟩
  filter_upwards [window ha.1 ha.2] with t h
  have hn : (1:ℝ) ≤ windowRadius energy a t := by exact_mod_cast h.1
  have hp : windowRadius energy a t ≠ 0 := Nat.ne_of_gt h.1
  simp only [zero_add, axial, hp, h.2, ↓reduceIte]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [spin]))

theorem radial_power {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) ^ 3 * avg r = (r : ℝ) ^ (3 - 2 * spin) := by
  have hp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  rw [sub_eq_add_neg, Real.rpow_add hp]
  congr 1
  exact_mod_cast (Real.rpow_natCast (r : ℝ) 3).symm

theorem window_sus : WindowSusceptibilityLower sus avg 0 energy := by
  refine ⟨nu energy, by rw [nu_eq]; norm_num, ?_⟩
  intro a ha
  refine ⟨Real.exp (-1), Real.exp_pos _, ?_⟩
  filter_upwards [window ha.1 ha.2] with t h
  rw [zero_add, mul_assoc, radial_power h.1, sus]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h.2) (by norm_num [spin]))
    (Real.exp_pos _).le

theorem window_box : WindowBoxUpper box avg 0 energy := by
  refine ⟨nu energy, by rw [nu_eq]; norm_num, ?_⟩
  intro a ha
  refine ⟨Real.exp (-1), Real.exp_pos _, ?_⟩
  filter_upwards [window ha.1 ha.2] with t h
  rw [zero_add, box, min_eq_left h.2, mul_assoc, radial_power h.1]

end
end PowerExample

namespace PowerExample

theorem infrared : InfraredBound box 0 := by
  refine ⟨1, one_pos, ?_⟩
  intro β _ r R hr hR
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  have hR' : (r : ℝ) ≤ R := Nat.cast_le.mpr hR
  have hx : 1 ≤ (R:ℝ) / r := (one_le_div hr').2 hR'
  have hx2 : 1 ≤ ((R:ℝ) / r)^2 := one_le_pow₀ hx
  rw [one_mul]
  by_cases h : radius β ≤ r
  · have he : box β R = box β r := by
      simp only [box, min_eq_right h, min_eq_right (h.trans hR)]
    rw [he]
    exact le_mul_of_one_le_left (by unfold box; positivity) hx2
  let s := 3 - 2 * spin
  have hs : 0 ≤ s := by norm_num [s, spin]
  have he : (R:ℝ)^s = ((R:ℝ) / r)^s * (r:ℝ)^s := by
    rw [← Real.mul_rpow (by positivity) hr'.le, div_mul_cancel₀ _ hr'.ne']
  have hxpow : ((R:ℝ) / r)^s ≤ ((R:ℝ)/r)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [s, spin])
  unfold box
  rw [min_eq_left (le_of_not_ge h)]
  calc
    _ ≤ Real.exp (-1) * (R:ℝ) ^ s := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (min_le_left _ _)) hs) (Real.exp_pos _).le
    _ = ((R:ℝ)/r)^s * (Real.exp (-1) * (r:ℝ)^s) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hxpow (by positivity)

theorem outer : SusceptibilityTail sus box axial 0 := by
  intro β hβ R
  let k := radius β
  let term := fun n : ℕ => ((n + R + 1 : ℕ) : ℝ) ^ 2 * axial β (n + R + 1)
  have hn : ∀ n, 0 ≤ term n :=
    fun n => mul_nonneg (sq_nonneg _) ((axial_bound β hβ).2.2 _).1
  have hs : Summable term := by
    apply summable_of_ne_finset_zero (s := Finset.range (k+1))
    intro n h
    rw [Finset.mem_range] at h
    have hgt : ¬ n + R < radius β := by change ¬ n + R < k; omega
    simp [term, axial, hgt]
  by_cases h : k ≤ R
  · have he : sus β = box β R := by simp [sus, box, min_eq_right (show radius β ≤ R from h)]
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (tsum_nonneg hn))
  have hk : 1 ≤ k := by omega
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ha : axial β k = Real.exp (-1) := by
    simp [axial, (show k ≠ 0 by omega), (show k ≤ radius β from le_rfl)]
  have hsingle := hs.le_tsum (k - R - 1) (fun n _ => hn n)
  have he : term (k - R - 1) = (k:ℝ)^2 * Real.exp (-1) := by
    unfold term
    rw [show k - R - 1 + R + 1 = k by omega, ha]
  rw [he] at hsingle
  have hb : sus β ≤ (k:ℝ)^2 * Real.exp (-1) := by
    rw [mul_comm, ← Real.rpow_two]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hk' (by norm_num [spin])) (Real.exp_pos _).le
  have hbox : 0 ≤ box β R := by unfold box; positivity
  change sus β ≤ box β R + 26 * ∑' n, term n
  linarith [show 0 ≤ ∑' n, term n from tsum_nonneg hn]

theorem conditional_upper : ConditionalCorrelationUpper length mag 0 energy := by
  intro b hb
  refine ⟨1, one_pos, 1, one_pos, ?_⟩
  filter_upwards [small_pos, length_upper b hb] with t ht h
  intro _
  have hpos := (axial_bound (0+t) (by linarith)).1
  have hl := Real.log_nonneg (show 1 ≤ 2 + length (0+t) by linarith)
  rw [one_mul]
  exact (div_le_self hpos.le (by linarith)).trans h

theorem regular : MagnetizationRegular mag 0 :=
  prop_3_29_bridge_proof dims avg_decay mag_exp mag_basic
    (heating_example_axial axial_bound length_upper)
    (heating_power_model dims avg_decay (fun β h n => ((axial_bound β h).2.2 n).1))

end PowerExample

open PowerExample in
theorem lowT_hypotheses_consistent_proof :
    ∃ (βc Δ E : ℝ) (ξp χp M : ℝ → ℝ) (T χT : ℝ → ℕ → ℝ) (A : ℕ → ℝ),
      CriticalDims Δ E ∧ CriticalAverageDecay A Δ ∧ MagnetizationBasic M βc ∧
        MagnetizationExponent M βc Δ E ∧ AxialMoment T ξp βc ∧ WindowAxialLower T A βc E ∧
        WindowSusceptibilityLower χp A βc E ∧ ConditionalCorrelationUpper ξp M βc E ∧
        MagnetizationRegular M βc ∧ InfraredBound χT βc ∧ WindowBoxUpper χT A βc E ∧
        SusceptibilityTail χp χT T βc := by
  exact ⟨0, spin, energy, PowerExample.length, sus, mag, axial, box, avg,
    dims, avg_decay, mag_basic, mag_exp, axial_bound, window_axial, window_sus,
    conditional_upper, regular, infrared, window_box, outer⟩

namespace PowerExample

/-- The extra quadratic term provides the required integral lower bound. -/
noncomputable def tension (β : ℝ) : ℝ := β ^ (3 / 2 : ℝ) + β ^ 2

theorem mag_lower : MeanFieldLower mag 0 := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards with t
  simp [mag, mag_eq]

theorem tension_nonneg : TensionNonneg tension 0 := by
  intro β hβ
  unfold tension
  positivity

theorem tension_deriv : TensionDerivLower tension mag 0 := by
  intro u v hu huv
  have he : (∫ β in u..v, 2 * mag β ^ 2) = ∫ β in u..v, 2 * β := by
    apply intervalIntegral.integral_congr
    intro β hβ
    rw [Set.uIcc_of_le huv] at hβ
    have hp := hu.trans_le hβ.1
    change 2 * mag β ^ 2 = 2 * β
    rw [mag, sub_zero, mag_eq, ← Real.sqrt_eq_rpow, Real.sq_sqrt hp.le]
  rw [he, intervalIntegral.integral_const_mul, integral_id, tension, tension]
  linarith [Real.rpow_le_rpow hu.le huv (show (0:ℝ) ≤ 3/2 by norm_num)]

theorem tension_upper : TensionPatchUpper tension 0 energy := by
  intro a ha
  have hr := logExp_window (show a < nu energy by linarith [ha.1, ha.2])
  have hpow := (LogExp.const one_pos).div (hr.pow 2)
  have h1 := heating_order (LogExp.id.rpow (3 / 2)) hpow
    (by push_cast; linarith [nu_eq, ha.1])
  have h2 := heating_order (LogExp.id.pow 2) hpow
    (by push_cast; linarith [nu_eq, ha.1])
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [h1, h2] with t ht₁ ht₂
  rw [zero_add, tension]
  apply (add_le_add ht₁ ht₂).trans
  rw [← add_div]
  norm_num

theorem tension_lower : TensionColumnLower tension mag avg 0 energy := by
  intro a ha η hη
  have hr := logExp_window (show a < nu energy by linarith [ha.1, ha.2])
  have hneg : -nu energy + a < 0 := by linarith [ha.1, ha.2]
  have hs := (hr.rpow (1 - 3 * η)).floor
    (mul_neg_of_neg_of_pos hneg (by linarith [hη.2]))
  have hnum := (((LogExp.const one_pos).mul LogExp.id).mul hs).mul
    ((tension_half mag_exp).pow 2)
  have hden := (PowerDecay.comp avg_decay hr hneg).mul (hr.rpow (energy + η))
  have hgap := heating_order (hnum.div hden) (LogExp.id.rpow (3 / 2)) (by
    push_cast
    rw [nu_eq, mag_eq]
    unfold spin energy
    linarith [ha.1, mul_pos (show 0 < 3 / 4 - a by linarith [nu_eq]) hη.1])
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hgap] with t ht
  rw [zero_add t, tension]
  exact ht.trans (le_add_of_nonneg_right (sq_nonneg _))

end PowerExample

open PowerExample in
theorem tension_hypotheses_consistent_proof :
    ∃ (βc Δ E : ℝ) (τ M : ℝ → ℝ) (A : ℕ → ℝ),
      CriticalDims Δ E ∧ CriticalAverageDecay A Δ ∧ MagnetizationExponent M βc Δ E ∧
        MagnetizationBasic M βc ∧ MeanFieldLower M βc ∧ TensionNonneg τ βc ∧
        TensionDerivLower τ M βc ∧ TensionPatchUpper τ βc E ∧ TensionColumnLower τ M A βc E := by
  exact ⟨0, spin, energy, tension, mag, avg, dims, avg_decay, mag_exp, mag_basic, mag_lower,
    tension_nonneg, tension_deriv, tension_upper, tension_lower⟩

namespace PowerExample
noncomputable section

def weight (n : ℕ) : ℝ := (n : ℝ) ^ (2 - 2 * energy)
def scale : ℝ := 1 / (1 + ∑' n, weight n)
def off (β : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) ≤ length |β| then scale * weight n else 0
def diagonal (β : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 2 - (∑' i, off β i) else 0
def shell (β : ℝ) (n : ℕ) : ℝ := diagonal β n + off β n

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem weight_sum : Summable weight :=
  Real.summable_nat_rpow.mpr (by norm_num [energy])

theorem scale_bounds : 0 < scale ∧ scale ≤ 1 := by
  have h : 0 ≤ ∑' i, weight i := tsum_nonneg weight_nonneg
  exact ⟨one_div_pos.mpr (by linarith), div_le_self one_pos.le (by linarith)⟩

theorem off_nonneg (β : ℝ) (n : ℕ) : 0 ≤ off β n := by
  unfold off
  split
  · exact mul_nonneg scale_bounds.1.le (weight_nonneg n)
  · exact le_rfl

theorem off_le (β : ℝ) (n : ℕ) : off β n ≤ scale * weight n := by
  unfold off
  split
  · exact le_rfl
  · exact mul_nonneg scale_bounds.1.le (weight_nonneg n)

theorem off_sum (β : ℝ) : Summable (off β) :=
  (weight_sum.mul_left scale).of_nonneg_of_le (off_nonneg β) (off_le β)

theorem off_total (β : ℝ) : ∑' n, off β n ≤ 1 := by
  have h := (off_sum β).tsum_le_tsum (off_le β) (weight_sum.mul_left scale)
  have hpos : 0 ≤ ∑' n, weight n := tsum_nonneg weight_nonneg
  rw [tsum_mul_left] at h
  apply h.trans
  unfold scale
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith

theorem diagonal_sum (β : ℝ) : Summable (diagonal β) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  simp [diagonal, hn]

theorem shell_total (β : ℝ) : Summable (shell β) ∧ ∑' i, shell β i = 2 := by
  refine ⟨(diagonal_sum β).add (off_sum β), ?_⟩
  unfold shell
  rw [(diagonal_sum β).tsum_add (off_sum β)]
  unfold diagonal
  rw [tsum_ite_eq]
  ring

theorem zero_shell (β : ℝ) : 1 ≤ shell β 0 ∧ shell β 0 ≤ 2 := by
  have hp : 0 ≤ ∑' i, off β i := tsum_nonneg (off_nonneg β)
  have hz : off β 0 = 0 := by
    simp [off, weight, Real.zero_rpow (show 2 - 2 * energy ≠ 0 by norm_num [energy])]
  simp only [shell, hz, add_zero, diagonal, ↓reduceIte]
  constructor <;> linarith [off_total β]

theorem shell_pos_index (β : ℝ) {n : ℕ} (hn : 0 < n) :
    shell β n = off β n := by simp [shell, diagonal, hn.ne']

theorem shell_nonneg (β : ℝ) (n : ℕ) : 0 ≤ shell β n := by
  by_cases hn : n = 0
  · subst n; exact zero_le_one.trans (zero_shell β).1
  rw [shell_pos_index β (Nat.pos_of_ne_zero hn)]
  exact off_nonneg β n

theorem shell_weight_le (β : ℝ) {n : ℕ} (hn : 0 < n) :
    shell β n ≤ weight n := by
  rw [shell_pos_index β hn]
  exact (off_le β n).trans (mul_le_of_le_one_left (weight_nonneg n) scale_bounds.2)

theorem shell_le_one (β : ℝ) {n : ℕ} (hn : 0 < n) : shell β n ≤ 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  exact (shell_weight_le β hn).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num [energy]))

theorem shell_trivial : ShellTrivialBound shell 0 := by
  have hu (β : ℝ) (n : ℕ) : shell β n ≤ 100 * ((n : ℝ) + 1)^2 := by
    by_cases hn : n = 0
    · subst n; norm_num; linarith [(zero_shell β).2]
    have hn' := shell_le_one β (Nat.pos_of_ne_zero hn)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact Eventually.of_forall fun t n => ⟨hu _ n, hu _ n⟩

end
end PowerExample

namespace PowerExample

theorem shell_window : WindowShellLaw shell 0 energy := by
  intro κ hκ ε hε
  refine ⟨1, scale, scale_bounds.1, scale, scale_bounds.1, ?_⟩
  filter_upwards [small_pos, small_lt_one] with t ht ht1
  intro n hn hn'
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ length t :=
    (hn'.trans (Real.rpow_le_rpow_of_exponent_ge ht ht1.le
      (show -nu energy ≤ -nu energy + κ by linarith [hκ.1]))).trans (le_max_right _ _)
  have he (β : ℝ) (hβ : |β| = t) :
      scale * (n : ℝ) ^ (2 - 2 * energy - ε) ≤ shell β n ∧
      shell β n ≤ scale * (n : ℝ) ^ (2 - 2 * energy + ε) := by
    rw [shell_pos_index β hn, off, hβ]
    simp only [h2, ↓reduceIte, weight]
    constructor <;> apply mul_le_mul_of_nonneg_left _ scale_bounds.1.le <;>
      apply Real.rpow_le_rpow_of_exponent_le h1 <;> linarith
  exact ⟨he _ (by simp [abs_of_pos ht]), he _ (by simp [abs_of_pos ht])⟩

theorem shell_middle : MiddleShellBound shell 0 energy := by
  intro κ hκ ε hε
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [small_pos, small_lt_one] with t ht ht1
  intro n hn
  have hnr := (Real.rpow_pos_of_pos ht _).trans_le hn
  have hn' : 0 < n := by exact_mod_cast hnr
  have hu : weight n ≤ 1 * (n : ℝ)^2 * t ^ ((nu energy - κ) * (2 * energy - 2 * ε)) := by
    rw [weight, sub_eq_add_neg, Real.rpow_add hnr, Real.rpow_two, one_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) hn
      (show -(2 * energy) ≤ 0 by norm_num [energy])).trans
    rw [← Real.rpow_mul ht.le]
    apply Real.rpow_le_rpow_of_exponent_ge ht ht1.le
    linarith [mul_pos (sub_pos.mpr hκ.2) hε]
  exact ⟨(shell_weight_le _ hn').trans hu, (shell_weight_le _ hn').trans hu⟩

theorem shell_far (β : ℝ) {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : -(2 * (n : ℝ)) ≤ w) :
    shell β n ≤ Real.exp 2 * (n : ℝ)^2 * Real.exp (w / length |β|) := by
  have hℓ : 0 < length |β| := zero_lt_one.trans_le (le_max_left _ _)
  have hn' : 0 < n := by omega
  by_cases h : (n:ℝ) ≤ length |β|
  · have hdiv : -2 ≤ w / length |β| := (le_div_iff₀ hℓ).mpr (by linarith)
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [mul_right_comm, ← Real.exp_add]
    exact (shell_le_one β hn').trans
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by linarith)) (one_le_pow₀ hn1))
  · simp only [shell_pos_index β hn', off, h, ↓reduceIte]
    positivity

theorem shell_below : SwitchingTailBelow shell (fun β => length |β|) 0 := by
  refine ⟨Real.exp 2, Real.exp_pos _, Eventually.of_forall fun t => ⟨?_, ?_⟩⟩
  · exact zero_lt_one.trans_le (le_max_left _ _)
  · exact fun n hn => shell_far _ hn (by linarith)

theorem shell_above : TruncatedTailAbove shell length 0 := by
  refine ⟨Real.exp 2, Real.exp_pos _, fun β hβ => ⟨zero_lt_one.trans_le (le_max_left _ _), ?_⟩⟩
  intro n hn
  refine ⟨shell_nonneg _ _, ?_⟩
  have h := shell_far β hn (w := -((n:ℝ) - 2)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rwa [abs_of_pos hβ] at h

theorem length_below : DisorderedCorrelationLength (fun β => length |β|) 0 energy := by
  have he : LogExp (fun t => t ^ (-nu energy)) (-nu energy) := by
    simpa only [one_mul] using LogExp.id.rpow (-nu energy)
  constructor
  · apply he.1.of_eventually_le
    filter_upwards [small_pos] with t ht
    simp only [zero_sub, abs_neg, abs_of_pos ht]
    exact le_max_right _ _
  · apply length_upper.of_eventually_le
    filter_upwards [small_pos] with t ht
    simp [abs_of_pos ht]

theorem pair_window : WindowPairLaw (fun n : ℕ => n)
    (fun _ n => (n : ℝ) ^ (-2 * energy)) 0 energy := by
  intro κ _ ε hε
  refine ⟨1, 1, one_pos, 1, one_pos, 1, one_pos, Eventually.of_forall ?_⟩
  intro t n hn _
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [one_mul]
  exact ⟨⟨Real.rpow_le_rpow_of_exponent_le hn' (by linarith),
           Real.rpow_le_rpow_of_exponent_le hn' (by linarith)⟩,
         Real.rpow_le_rpow_of_exponent_le hn' (by linarith),
         Real.rpow_le_rpow_of_exponent_le hn' (by linarith)⟩

end PowerExample

namespace PowerExample

theorem heat_integral : EnergyIntegralBelow (fun β => 2 * β) (fun _ => 6) 0 := by
  refine ⟨1, one_pos, fun t _ => ⟨intervalIntegrable_const, ?_⟩⟩
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem heat_fatou : EnergyFatouAbove (fun β => 2 * β) (fun _ => 6) 0 := by
  intro x y _ _
  rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
    show 6 * (y - x) = 3 * (2 * y - 2 * x) by ring]

theorem heat_excess : EnergyExcessSplit (fun β => 2 * β) 0 energy := by
  intro κ hκ ε _
  have hr := (logExp_window hκ.2).tendsto_atTop (by linarith [hκ.2])
  have hl := Real.tendsto_log_atTop.comp hr
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [small_pos, hr.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop 1)] with t ht hn hlog
  rw [zero_add, mul_zero, sub_zero]
  apply le_add_of_nonneg_of_le (by positivity)
  have hpow := Real.one_le_rpow hn (le_max_right (3 - 2 * energy + 2 * ε) 0)
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hpow hlog)

end PowerExample

open PowerExample in
theorem heat_hypotheses_consistent_proof :
    ∃ (βc Δ E : ℝ) (C S u ξ ξp M : ℝ → ℝ) (K Cov : ℝ → ℕ → ℝ),
      CriticalDims Δ E ∧ WindowPairLaw (fun n : ℕ => n) Cov βc E ∧
        FluctuationSumBelow C K βc ∧ FluctuationSumAbove S K βc ∧
        ShellTrivialBound K βc ∧ DiagonalLower K βc ∧ WindowShellLaw K βc E ∧
        MiddleShellBound K βc E ∧ SwitchingTailBelow K ξ βc ∧
        DisorderedCorrelationLength ξ βc E ∧ TruncatedTailAbove K ξp βc ∧
        MagnetizationBasic M βc ∧ ConditionalCorrelationUpper ξp M βc E ∧
        MagnetizationRegular M βc ∧ EnergyIntegralBelow u C βc ∧
        EnergyFatouAbove u S βc ∧ EnergyExcessSplit u βc E := by
  refine ⟨0, spin, energy, (fun _ => 6), (fun _ => 6), (fun β => 2 * β),
    (fun β => PowerExample.length |β|), PowerExample.length, mag, shell,
    (fun _ n => (n : ℝ) ^ (-2 * energy)), dims, pair_window, ?_, ?_,
    shell_trivial, ?_, shell_window, shell_middle, shell_below, length_below,
    shell_above, mag_basic, conditional_upper, regular, heat_integral, heat_fatou, heat_excess⟩
  · filter_upwards with t
    exact ⟨shell_nonneg _, (shell_total _).1, by rw [(shell_total _).2]; norm_num⟩
  · exact fun β _ => ⟨shell_nonneg _, by rw [(shell_total _).2]; norm_num⟩
  · exact ⟨1, one_pos, Eventually.of_forall fun t => ⟨(zero_shell _).1, (zero_shell _).1⟩⟩

end IsingScalingLaws
