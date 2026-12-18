-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Proofs.PowerTools
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.FieldSimp

/-! # Correlation length and susceptibility in the ordered phase

The axial estimate bounds the inverse length via a logarithm. In the
other direction a monotone comparison absorbs the logarithm of the
unknown length itself. Outside a slightly larger box the exponential
tail is dominated by a summable sequence of inverse squares.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

theorem low_log_negligible {s : ℝ} (hs : s < 0) (C D : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), C + D * Real.log t < t ^ s := by
  have hc := (tendsto_rpow_neg_nhdsGT_zero hs).const_div_atTop C
  have hd := (tendsto_log_div_rpow_nhdsGT_zero hs).const_mul D
  filter_upwards [small_pos, (hc.add hd).eventually_lt_const
    (show 0 + D * 0 < 1 by simp)] with t ht h
  rw [← mul_div_assoc, ← add_div] at h
  simpa only [one_mul] using (div_lt_iff₀ (Real.rpow_pos_of_pos ht _)).mp h

theorem low_nu_pos {Δ E : ℝ} (h : CriticalDims Δ E) : 0 < nu E :=
  div_pos one_pos (by linarith [h.2.2.2])

theorem prop_3_2_proof {βc Δ E : ℝ} {ξp χp : ℝ → ℝ} {T : ℝ → ℕ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ) (hax : AxialMoment T ξp βc)
    (hwin : WindowAxialLower T A βc E) (hχ : WindowSusceptibilityLower χp A βc E) :
    LogLower (fun t => ξp (βc + t)) (-nu E) ∧ LogLower (fun t => χp (βc + t)) (-gammaExp Δ E) := by
  have hν := low_nu_pos hdims
  constructor
  · intro ε hε
    obtain ⟨a₀, ha₀, hw⟩ := hwin
    obtain ⟨a, ha, ha'⟩ := exists_between
      (show (0:ℝ) < min a₀ (min (nu E) ε) from lt_min ha₀ (lt_min hν hε))
    obtain ⟨ha₀', haν, haε⟩ := (show a < a₀ ∧ a < nu E ∧ a < ε by simpa using ha')
    obtain ⟨c, hc, hb⟩ := hw a ⟨ha, ha₀'⟩
    have hr := logExp_window haν
    have hca := (LogExp.const hc).mul (PowerDecay.comp hA hr (by linarith))
    let q := 0 + (-nu E + a) * -(2 * Δ) + 1
    let d := (ε - a) / 2
    have hd : 0 < d := by unfold d; linarith
    filter_upwards [small_pos, hb, hca.1 1 one_pos, hr.1 d hd,
      low_log_negligible (neg_neg_of_pos hd) 0 (-q)] with t ht hlow hca' hr' hlog
    obtain ⟨hx, h0, hT⟩ := hax (βc+t) (by linarith)
    have hle : t ^ q ≤ Real.exp (-(windowRadius E a t : ℝ) / ξp (βc+t)) :=
      (hca'.trans hlow).trans ((hT _).2.trans
        (mul_le_of_le_one_left (Real.exp_pos _).le h0))
    have hh := Real.log_le_log (Real.rpow_pos_of_pos ht _) hle
    rw [Real.log_rpow ht, Real.log_exp] at hh
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ht (-d))
    rw [← Real.rpow_add ht, show -nu E + ε + -d = -nu E + a + d by unfold d; ring]
    apply hr'.trans
    have hq := (le_div_iff₀ hx).mp hh
    linarith [mul_lt_mul_of_pos_right hlog hx]
  · intro ε hε
    obtain ⟨a₀, ha₀, hw⟩ := hχ
    obtain ⟨a, ha, ha'⟩ := exists_between
      (show (0:ℝ) < min a₀ (min (nu E) (ε / 3)) from
        lt_min ha₀ (lt_min hν (by linarith)))
    obtain ⟨ha₀', haν, haε⟩ := (show a < a₀ ∧ a < nu E ∧ a < ε / 3 by simpa using ha')
    obtain ⟨c, hc, hb⟩ := hw a ⟨ha, ha₀'⟩
    have hr := logExp_window haν
    have he := ((LogExp.const hc).mul (hr.pow 3)).mul (PowerDecay.comp hA hr (by linarith))
    have hl := he.1.of_eventually_le (g := fun t => χp (βc + t)) hb
    let z := 0 + (-nu E + a) * (↑(3:ℕ) : ℝ) + (-nu E + a) * -(2 * Δ)
    have hgap : z < -gammaExp Δ E + ε := by
      unfold z gammaExp
      push_cast
      nlinarith [hdims.1]
    simpa only [z, add_sub_cancel] using hl (-gammaExp Δ E + ε - z) (sub_pos.mpr hgap)

/-- The logarithm grows too slowly to spoil monotonicity of the quotient. -/
theorem low_quotient_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x / (1 + Real.log (2 + x)) ≤ y / (1 + Real.log (2 + y)) := by
  have h2x : 0 < 2 + x := by linarith
  have h2y : 0 < 2 + y := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos h2y h2x)
  rw [Real.log_div h2y.ne' h2x.ne'] at hlog
  have hr : (2 + y) / (2 + x) ≤ y / x := by
    rw [div_le_div_iff₀ h2x hx]
    linarith
  have hdiff := (le_div_iff₀ hx).mp (show Real.log (2 + y) - Real.log (2 + x) + 1 ≤ y / x
    by linarith)
  have hn := Real.log_nonneg (show 1 ≤ 2 + x by linarith)
  rw [div_le_div_iff₀ (by linarith) (by linarith [Real.log_nonneg (show 1 ≤ 2 + y by linarith)])]
  linarith [mul_le_mul_of_nonneg_right hxy hn]

/-- This inversion also works for exponents for which the test power tends to zero. -/
theorem low_invert_bound (a C : ℝ) {d : ℝ} (hd : 0 < d) (hc : 0 < C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ (a + d) <
      t ^ a / (1 + Real.log (2 + t ^ a)) := by
  let b := min 0 a
  filter_upwards [small_pos, small_lt_one,
    low_log_negligible (neg_neg_of_pos hd) (C * (1 + Real.log 3)) (C * b)] with t ht ht1 h
  have h1 : 1 ≤ t ^ b := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1.le (show b ≤ 0 from min_le_left _ _)
  have h2 : t ^ a ≤ t ^ b := Real.rpow_le_rpow_of_exponent_ge ht ht1.le (min_le_right _ _)
  have ha := Real.rpow_pos_of_pos ht a
  have hlog := Real.log_le_log (show 0 < 2 + t ^ a by linarith)
    (show 2 + t ^ a ≤ 3 * t ^ b by linarith)
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ht b).ne', Real.log_rpow ht] at hlog
  have hlt : C * (1 + Real.log (2 + t ^ a)) < t ^ (-d) := by
    linarith [mul_le_mul_of_nonneg_left hlog hc.le]
  have hden : 0 < 1 + Real.log (2 + t ^ a) :=
    add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by linarith))
  rw [lt_div_iff₀ hden]
  calc
    _ = C * (1 + Real.log (2 + t ^ a)) * t ^ (a + d) := by ring
    _ < t ^ (-d) * t ^ (a + d) := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos ht _)
    _ = _ := by rw [← Real.rpow_add ht, show -d + (a + d) = a by ring]

theorem thm_3_30_xi_upper_proof {βc E : ℝ} {ξp M : ℝ → ℝ} (hMb : MagnetizationBasic M βc)
    (hcond : ConditionalCorrelationUpper ξp M βc E) (hreg : MagnetizationRegular M βc) :
    LogUpper (fun t => ξp (βc + t)) (-nu E) := by
  intro ε hε
  have hd : 0 < ε / 2 := by linarith
  obtain ⟨a, ha, C, hc, hu⟩ := hcond _ hd
  have hi := low_invert_bound (-nu E - ε) C hd hc
  rw [show -nu E - ε + ε / 2 = -nu E - ε / 2 by ring] at hi
  filter_upwards [small_pos, hi, hu,
    (hreg a ha).eventually_const_lt (show (2:ℝ) / 3 < 1 by norm_num)] with t ht hi' hu' hr
  have hm := hMb.2 (βc + t) (by linarith)
  have hb := hu' ((lt_div_iff₀ hm).mp hr).le
  by_contra! h
  exact hi'.not_ge ((low_quotient_mono (Real.rpow_pos_of_pos ht _) h.le).trans hb)

/-- Once the radius exceeds the largest relevant length by a power,
the polynomial shell count is absorbed by the exponential uniformly
in both radius and length. -/
theorem low_tail_envelope {ν b : ℝ} (hν : 0 < ν) (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x n : ℝ, 0 < x → x ≤ t ^ (-ν - b / 2) →
      t ^ (-ν - b) ≤ n → n ^ 4 * Real.exp (-n / x) ≤ 1 := by
  let p := (ν + b / 2) / (b / 2)
  have hp : 0 < p := by unfold p; positivity
  have hid : (-b / 2) * p = -ν - b / 2 := by
    unfold p
    field_simp
    ring
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1+p) * 4) 1 one_pos
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (he.eventually_lt_const zero_lt_one)
  filter_upwards [small_pos,
    (tendsto_rpow_neg_nhdsGT_zero (show -b / 2 < 0 by linarith)).eventually
      (eventually_ge_atTop Y)] with t ht htY
  intro x n hx hu hn
  have hn' := (Real.rpow_pos_of_pos ht _).trans_le hn
  let y := n / x
  have hy : 0 < y := div_pos hn' hx
  have hy' : t ^ (-b / 2) ≤ y := by
    apply (le_div_iff₀ hx).2
    calc
      _ ≤ t ^ (-b / 2) * t ^ (-ν - b / 2) :=
        mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos ht _).le
      _ = t ^ (-ν - b) := by rw [← Real.rpow_add ht, show -b / 2 + (-ν - b / 2) = -ν - b by ring]
      _ ≤ n := hn
  have hxy : x ≤ y ^ p := by
    rw [← hid, Real.rpow_mul ht.le] at hu
    exact hu.trans (Real.rpow_le_rpow (Real.rpow_pos_of_pos ht _).le hy' hp.le)
  have hny : n ≤ y ^ (1 + p) := by
    rw [Real.rpow_add hy, Real.rpow_one]
    exact (div_mul_cancel₀ n hx.ne').symm.le.trans (mul_le_mul_of_nonneg_left hxy hy.le)
  have h4 : y ^ ((1+p) * 4) = (y ^ (1+p)) ^ (4:ℕ) := by
    rw [Real.rpow_mul hy.le]
    exact_mod_cast Real.rpow_natCast (y ^ (1+p)) 4
  have hfin := hY y (htY.trans hy')
  rw [h4, neg_one_mul] at hfin
  rw [neg_div]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn'.le hny 4)
    (Real.exp_pos _).le).trans hfin.le

/-- The comparison proves summability of the series as well as its bound. -/
theorem low_outer_sum {βc E : ℝ} {ξp : ℝ → ℝ} {T : ℝ → ℕ → ℝ}
    (hν : 0 < nu E) {b : ℝ} (hb : 0 < b) (hax : AxialMoment T ξp βc)
    (hξ : LogUpper (fun t => ξp (βc + t)) (-nu E)) :
    ∃ B > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      let R := windowRadius E (-b) t
      26 * ∑' n : ℕ, ((n + R + 1 : ℕ) : ℝ) ^ 2 * T (βc + t) (n + R + 1) ≤ B := by
  let major : ℕ → ℝ := fun n => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hs : Summable major :=
    (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)).comp_injective
      (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
  have hmajor : ∀ n, 0 ≤ major n := by intro n; unfold major; positivity
  have hm : 0 ≤ ∑' n, major n := tsum_nonneg hmajor
  refine ⟨26 * (∑' n, major n) + 1, by linarith, ?_⟩
  filter_upwards [small_pos, hξ (b/2) (by linarith), low_tail_envelope hν hb]
    with t ht hu henv
  obtain ⟨hx, hzero, hpair⟩ := hax (βc + t) (by linarith)
  let R := windowRadius E (-b) t
  let u := fun n : ℕ => ((n + R + 1 : ℕ) : ℝ) ^ 2 * T (βc + t) (n + R + 1)
  have hnn : ∀ n, 0 ≤ u n :=
    fun n => mul_nonneg (sq_nonneg _) (hpair _).1
  have hdom : ∀ n, u n ≤ major n := by
    intro n
    let m := n + R + 1
    have hr : t ^ (-nu E - b) ≤ (m : ℝ) := by
      have h := Nat.lt_floor_add_one (t ^ (-nu E + -b))
      change t ^ (-nu E - b) ≤ ((n + ⌊t ^ (-nu E + -b)⌋₊ + 1 : ℕ) : ℝ)
      push_cast
      rw [sub_eq_add_neg]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hbound := henv _ _ hx hu hr
    have hf := (hpair m).2.trans (mul_le_of_le_one_left (Real.exp_pos _).le hzero)
    have hn : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by unfold m; exact_mod_cast (by omega : n + 1 ≤ n + R + 1)
    rw [show major n = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 from (one_div _).symm]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      u n * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ u n * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2) (hnn n)
      _ = (m : ℝ) ^ 4 * T (βc + t) m := by unfold u m; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ (m:ℝ)^4)).trans hbound
  have hsum := (hs.of_nonneg_of_le hnn hdom).tsum_le_tsum hdom hs
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 26)).trans (le_add_of_nonneg_right one_pos.le)

theorem lemma_3_3_chi_proof {βc Δ E : ℝ} {ξp χp : ℝ → ℝ} {T χT : ℝ → ℕ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ) (hax : AxialMoment T ξp βc)
    (hir : InfraredBound χT βc) (hbox : WindowBoxUpper χT A βc E)
    (htail : SusceptibilityTail χp χT T βc)
    (hξ : LogUpper (fun t => ξp (βc + t)) (-nu E)) :
    LogUpper (fun t => χp (βc + t)) (-gammaExp Δ E) := by
  intro ε hε
  have hν := low_nu_pos hdims
  obtain ⟨C, hc, hir'⟩ := hir
  obtain ⟨a₀, ha₀, hw⟩ := hbox
  obtain ⟨a, ha, ha'⟩ := exists_between
    (show (0:ℝ) < min a₀ (min (nu E) (ε / 3)) from
      lt_min ha₀ (lt_min hν (by linarith)))
  obtain ⟨ha₀', haν, haε⟩ := (show a < a₀ ∧ a < nu E ∧ a < ε / 3 by simpa using ha')
  obtain ⟨D, hd, hb⟩ := hw a ⟨ha, ha₀'⟩
  obtain ⟨B, hB, hout⟩ := low_outer_sum hν ha hax hξ
  let r := windowRadius E a
  let R := windowRadius E (-a)
  have hr := logExp_window haν
  have hR := logExp_window (E := E) (κ := -a) (by linarith)
  let F := fun t => C * ((R t : ℝ) / r t) ^ 2 * (D * (r t : ℝ) ^ 3 * A (r t))
  let z := -gammaExp Δ E - a * (1 + 2 * Δ)
  have he : LogExp F z := by
    have h := ((LogExp.const hc).mul ((hR.div hr).pow 2)).mul
      (((LogExp.const hd).mul (hr.pow 3)).mul (PowerDecay.comp hA hr (by linarith)))
    convert h using 1
    unfold z gammaExp
    push_cast
    ring
  have hγ : 0 < gammaExp Δ E := mul_pos (by linarith [hdims.2.1]) hν
  have hz : z < 0 := by
    unfold z
    nlinarith [hdims.1]
  have hgap : -gammaExp Δ E - ε < z := by
    unfold z
    nlinarith [hdims.2.1]
  have hu := ((LogExp.const (show 0 < 1 + B by linarith)).mul he).2
    (z - (-gammaExp Δ E - ε)) (sub_pos.mpr hgap)
  rw [zero_add, sub_sub_cancel] at hu
  filter_upwards [small_pos, small_lt_one, hb, hout, hu,
    (hr.tendsto_atTop (by linarith)).eventually (eventually_ge_atTop 1),
    (he.tendsto_atTop hz).eventually (eventually_ge_atTop 1)] with t ht ht1 hbox' htail' hu' hr' hf
  have hr1 : 1 ≤ r t := by exact_mod_cast hr'
  have hrR : r t ≤ R t := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by linarith : -nu E + -a ≤ -nu E + a))
  have hsmall : χT (βc+t) (R t) ≤ F t :=
    (hir' _ (by linarith) _ _ hr1 hrR).trans
      (mul_le_mul_of_nonneg_left hbox' (mul_nonneg hc.le (sq_nonneg _)))
  have htotal := (htail (βc+t) (by linarith) (R t)).trans (add_le_add hsmall htail')
  exact htotal.trans (le_trans (by linarith [mul_le_mul_of_nonneg_left hf hB.le] :
    F t + B ≤ (1 + B) * F t) hu')

theorem thm_1_2_proof {βc Δ E : ℝ} {ξp χp M : ℝ → ℝ} {T χT : ℝ → ℕ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ) (hMb : MagnetizationBasic M βc)
    (hax : AxialMoment T ξp βc) (hwin : WindowAxialLower T A βc E)
    (hχ : WindowSusceptibilityLower χp A βc E) (hcond : ConditionalCorrelationUpper ξp M βc E)
    (hreg : MagnetizationRegular M βc) (hir : InfraredBound χT βc)
    (hbox : WindowBoxUpper χT A βc E) (htail : SusceptibilityTail χp χT T βc) :
    LogExp (fun t => ξp (βc + t)) (-nu E) ∧ LogExp (fun t => χp (βc + t)) (-gammaExp Δ E) := by
  obtain ⟨hξlo, hχlo⟩ := prop_3_2_proof hdims hA hax hwin hχ
  have hξhi := thm_3_30_xi_upper_proof hMb hcond hreg
  exact ⟨⟨hξlo, hξhi⟩, hχlo, lemma_3_3_chi_proof hdims hA hax hir hbox htail hξhi⟩

end IsingScalingLaws
