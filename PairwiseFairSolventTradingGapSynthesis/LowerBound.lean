/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.TowerDeadlines
public import PairwiseFairSolventTradingGapSynthesis.LogStar
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The lower bound without solvency

The number of tower windows (Claim D), the last first-phase deadline (inequality (3)), and Part (a) of the written
proof for one law whose pairs satisfy `|E r_s r_t| ≤ ρ` and one rule, for `T ≥ 2`, `ρ ∈ [0, 1]` and
`c ∈ [0, 1/2]`. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset MeasureTheory

theorem add_one_le_two_rpow {x : ℝ} (h : 1 ≤ x) : x + 1 ≤ (2 : ℝ) ^ x := by
  have := one_add_mul_self_le_rpow_one_add (by norm_num : (-1 : ℝ) ≤ 1) h
  norm_num at this
  linarith

theorem two_mul_le_two_rpow {x : ℝ} (h : 2 ≤ x) : 2 * x ≤ (2 : ℝ) ^ x := by
  have h1 := add_one_le_two_rpow (x := x - 1) (by linarith)
  have h2 : (2 : ℝ) ^ x = 2 * 2 ^ (x - 1) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
  linarith

theorem sq_le_two_rpow {x : ℝ} (h : 4 ≤ x) : x ^ 2 ≤ (2 : ℝ) ^ x := by
  have h1 := two_mul_le_two_rpow (x := x / 2) (by linarith)
  have h2 : (2 : ℝ) ^ x = (2 ^ (x / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
  rw [h2]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- The step for the numbers `v_i` in the proof of Claim D. -/
theorem tower_step (a i : ℕ) :
    4 * towerExp a (i + 1) ^ 2 + 5 ≤ 2 ^ (4 * towerExp a i ^ 2 + 5) := by
  have h : 4 * towerExp a (i + 1) ^ 2 = 2 ^ (4 * towerExp a i ^ 2 + 4) := by
    simp only [towerExp]; rw [← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; ring
  have h1 : 5 ≤ 2 ^ (4 * towerExp a i ^ 2 + 4) :=
    calc 5 ≤ 2 ^ 4 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h, pow_succ 2 (4 * towerExp a i ^ 2 + 4)]; omega

theorem logStar_tower (a i : ℕ) : logStar ((4 * towerExp a i ^ 2 + 5 : ℕ) : ℝ) ≤
    i + logStar ((4 * towerExp a 0 ^ 2 + 5 : ℕ) : ℝ) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have h1 : ((4 * towerExp a (i + 1) ^ 2 + 5 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((4 * towerExp a i ^ 2 + 5 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast tower_step a i
    have := (logStar_mono h1).trans (logStar_two_rpow_le _)
    omega

theorem logStar_tower_zero (a : ℕ) {x : ℝ} (hx : 1 ≤ x) (ha : (deadline a : ℝ) ≤ x) :
    logStar ((4 * towerExp a 0 ^ 2 + 5 : ℕ) : ℝ) ≤ logStar x + 4 := by
  have hL : ((towerExp a 0 : ℕ) : ℝ) ≤ 2 * x + 2 := by
    cases a with
    | zero => simp only [towerExp]; norm_num; linarith
    | succ b =>
      have h1 : 3 * 2 ^ b - 1 < deadline (b + 1) := Nat.lt_two_pow_self
      have h2 : towerExp (b + 1) 0 ≤ 2 * deadline (b + 1) := by
        simp only [towerExp, pow_succ]; omega
      have h3 : ((towerExp (b + 1) 0 : ℕ) : ℝ) ≤ 2 * deadline (b + 1) := by exact_mod_cast h2
      linarith
  set s := (2 : ℝ) ^ x with hs
  set y := (2 : ℝ) ^ s with hy
  have h1 : x + 1 ≤ s := add_one_le_two_rpow hx
  have h2 : 2 * s ≤ y := two_mul_le_two_rpow (by linarith)
  have hy4 : 4 ≤ y := by linarith
  have h3 := sq_le_two_rpow hy4
  have h4 := two_mul_le_two_rpow (x := y) (by linarith)
  have hv : ((4 * towerExp a 0 ^ 2 + 5 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ y) := by
    have h5 : ((towerExp a 0 : ℕ) : ℝ) ^ 2 ≤ y ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
    have h6 : (2 : ℝ) ^ (y + 3) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ y) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h7 : (2 : ℝ) ^ (y + 3) = 8 * 2 ^ y := by
      rw [Real.rpow_add two_pos]; norm_num; ring
    push_cast
    linarith
  have e1 := logStar_two_rpow_le ((2 : ℝ) ^ y)
  have e2 := logStar_two_rpow_le y
  have e3 := logStar_two_rpow_le s
  have e4 := logStar_two_rpow_le x
  have e5 := logStar_mono hv
  rw [← hy] at e3
  rw [← hs] at e4
  omega

/-- **Claim D** of the written proof. -/
theorem window_count (a k T : ℕ) (hT : T < 2 ^ towerExp a (k + 1)) {x : ℝ} (hx : 1 ≤ x)
    (ha : (deadline a : ℝ) ≤ x) : logStar (T : ℝ) ≤ k + 6 + logStar x := by
  have h1 : (T : ℝ) ≤ (2 : ℝ) ^ ((4 * towerExp a (k + 1) ^ 2 + 5 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have h2 : towerExp a (k + 1) ≤ 4 * towerExp a (k + 1) ^ 2 + 5 := by
      have := Nat.le_self_pow (n := 2) (by norm_num) (towerExp a (k + 1)); omega
    exact_mod_cast hT.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have h2 := (logStar_mono h1).trans (logStar_two_rpow_le _)
  have h3 := logStar_tower a (k + 1)
  have h4 := logStar_tower_zero a hx ha
  omega

theorem logb_two_three : Real.logb 2 3 ≤ 5 / 3 := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
  have h : ((2 : ℝ) ^ (5 / 3 : ℝ)) ^ 3 = 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
  by_contra hlt
  rw [not_le] at hlt
  have := pow_lt_pow_left₀ hlt (by positivity) (three_ne_zero)
  rw [h] at this
  norm_num at this

/-- Inequality (3) of the written proof. -/
theorem logLog_le_of_lt_deadline {a : ℕ} {x : ℝ} (h : x < deadline (a + 1)) : logLog x ≤ a + 5 / 3 := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : max x 2 ≤ (2 : ℝ) ^ ((3 : ℝ) * 2 ^ a) := by
    have e : (2 : ℝ) ^ ((3 : ℝ) * 2 ^ a) = ((2 ^ (3 * 2 ^ a) : ℕ) : ℝ) := by
      rw [show (3 : ℝ) * 2 ^ a = ((3 * 2 ^ a : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; ring
    rw [e]
    refine max_le (h.le.trans ?_) ?_
    · exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    · have : 2 ^ 1 ≤ 2 ^ (3 * 2 ^ a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
  have h3 : (2 : ℝ) ≤ max x 2 := le_max_right _ _
  have h4 : Real.logb 2 (max x 2) ≤ 3 * 2 ^ a := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]; exact h2
  have h5 : 0 < Real.logb 2 (max x 2) := Real.logb_pos one_lt_two (by linarith)
  calc logLog x ≤ Real.logb 2 (3 * 2 ^ a) := Real.logb_le_logb_of_le one_lt_two h5 h4
    _ = Real.logb 2 3 + a := by
        rw [Real.logb_mul (by norm_num) (by positivity), ← Real.rpow_natCast,
          Real.logb_rpow two_pos (by norm_num)]
    _ ≤ _ := by linarith [logb_two_three]

theorem exists_deadline {x : ℝ} (hx : 0 ≤ x) : ∃ a, (deadline a : ℝ) ≤ x ∧ x < deadline (a + 1) := by
  have hex : ∃ a, x < deadline (a + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine ⟨n, hn.trans_le ?_⟩
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    have h3 : 3 * 2 ^ n - 1 < 2 ^ (3 * 2 ^ n - 1) := Nat.lt_two_pow_self
    have : n ≤ deadline (n + 1) := by simp only [deadline]; omega
    exact_mod_cast this
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | b
  · simpa [deadline] using hx
  · exact not_lt.1 (Nat.find_min hex (by omega : b < Nat.find hex))

theorem exists_window (a T : ℕ) :
    ∃ k, (k = 0 ∨ 2 ^ towerExp a k ≤ T) ∧ T < 2 ^ towerExp a (k + 1) := by
  have hex : ∃ k, T < 2 ^ towerExp a (k + 1) := by
    refine ⟨T, ?_⟩
    have h1 := towerExp_ge a (T + 1)
    have h2 : towerExp a (T + 1) < 2 ^ towerExp a (T + 1) := Nat.lt_two_pow_self
    omega
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | b
  · exact Or.inl rfl
  · exact Or.inr (not_lt.1 (Nat.find_min hex (by omega : b < Nat.find hex)))

/-- Step 5 of the written proof. -/
theorem rate_le_expected_mistakes {Ω : Type} [Fintype Ω] {T : ℕ} (hT : 2 ≤ T) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {w : Ω → ℝ} {x : ℕ → Ω → Bool} (H : Weighted T ρ w x) :
    rate T ρ - 9.4 ≤ ∑ ω, w ω * ((missSet w x T ω).card : ℝ) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  rcases eq_or_lt_of_le hρ.1 with h0 | h0
  · subst h0
    obtain ⟨a, ha, ha'⟩ := exists_deadline hT0.le
    have h1 := expected_mistakes_tower H a 0 (by exact_mod_cast ha) (by simp) (Or.inl rfl)
    have h2 := logLog_le_of_lt_deadline ha'
    have h3 : rate T 0 = logLog T := by simp [rate, pairHorizon, starExcess]
    rw [h3]
    norm_num at h1 ⊢
    linarith
  · have hx : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith [hρ.2]
    obtain ⟨a, ha, ha'⟩ := exists_deadline (x := min (T : ℝ) (1 / ρ)) (by positivity)
    obtain ⟨k, hk, hk'⟩ := exists_window a T
    have ha1 : (deadline a : ℝ) ≤ 1 / ρ := ha.trans (min_le_right _ _)
    have h1 := expected_mistakes_tower H a k (by exact_mod_cast ha.trans (min_le_left _ _))
      (by rwa [le_div_iff₀ h0] at ha1) hk
    have h2 := logLog_le_of_lt_deadline ha'
    have h3 := window_count a k T hk' hx ha1
    have h4 : (logStar (T : ℝ) : ℝ) - logStar (1 / ρ) ≤ k + 6 := by
      have : (logStar (T : ℝ) : ℝ) ≤ k + 6 + logStar (1 / ρ) := by exact_mod_cast h3
      linarith
    have h5 : starExcess T ρ ≤ k + 6 := by
      rw [starExcess, ite_eq_right h0.ne']
      exact max_le (by positivity) h4
    have h6 : (1 - ρ) * starExcess T ρ ≤ (1 - ρ) * k + 6 := by
      have h7 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hρ.2)
      nlinarith [hρ.2, h0]
    have h7 : (9.4 : ℝ) = 47 / 5 := by norm_num
    rw [rate, pairHorizon, ite_eq_right h0.ne', h7]
    linarith

/-- The bit `t` of an outcome, `false` outside the range. -/
def bitAt {T : ℕ} (t : ℕ) (ω : Fin T → Bool) : Bool := if h : t < T then ω ⟨t, h⟩ else false

theorem take_ofFn {T : ℕ} (ω : Fin T → Bool) {i : ℕ} (hi : i ≤ T) :
    (List.ofFn ω).take i = List.ofFn (past bitAt i ω) := by
  apply List.ext_getElem
  · simp [hi]
  · intro n h1 h2
    have hn : n < T := by simp at h2; omega
    simp [past, bitAt, hn]

theorem weighted_of_pairsWithin {T : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) {P : Measure (Fin T → Bool)}
    (hP : PairsWithin ρ P) : Weighted T ρ (fun ω => P.real {ω}) (bitAt (T := T)) := by
  have := hP.isProbabilityMeasure
  have hsum : ∀ f : (Fin T → Bool) → ℝ, ∑ ω, P.real {ω} * f ω = ∫ ω, f ω ∂P := fun f => by
    rw [integral_fintype Integrable.of_finite]; rfl
  refine ⟨fun _ => measureReal_nonneg, ?_, h0, fun s hs t ht hst => ?_⟩
  · simp
  · rw [hsum]
    simp only [bitAt, hs, ht, dite_true]
    rcases lt_or_gt_of_ne hst with h | h
    · exact hP.pair ⟨s, hs⟩ ⟨t, ht⟩ h
    · have := hP.pair ⟨t, ht⟩ ⟨s, hs⟩ h
      simpa only [mul_comm] using this

/-- **Part (a)** of the written proof, for one law and one rule. -/
theorem lower_bound_law {T : ℕ} (hT : 2 ≤ T) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) (P : Measure (Fin T → Bool)) (hP : PairsWithin ρ P) (θ : Rule) :
    2 * (1 - 2 * c) * (rate T ρ - 9.4) ≤ expectedGap c θ P := by
  have := hP.isProbabilityMeasure
  have H := weighted_of_pairsWithin hρ.1 hP
  have h1 := rate_le_expected_mistakes hT hρ H
  set w : (Fin T → Bool) → ℝ := fun ω => P.real {ω} with hw
  have hE : expectedGap c θ P = ∑ ω, w ω * tradingGap c θ (List.ofFn ω) := by
    rw [expectedGap, integral_fintype Integrable.of_finite]; rfl
  have h2 : ∀ ω : Fin T → Bool, (1 - 2 * c) *
      ∑ i ∈ range T, (1 - (θ (List.ofFn (past bitAt i ω)) : ℝ) * sign (bitAt i ω)) ≤
      tradingGap c θ (List.ofFn ω) := fun ω => by
    refine le_trans (le_of_eq ?_) (tradingGap_ge hc.1 θ (List.ofFn ω))
    rw [List.length_ofFn]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [take_ofFn ω hi.le, move_succ _ i (by simpa using hi)]
    simp [bitAt, hi]
  have h3 : ∑ ω, w ω * ((missSet w bitAt T ω).card : ℝ) * 2 ≤
      ∑ ω, w ω * ∑ i ∈ range T, (1 - (θ (List.ofFn (past bitAt i ω)) : ℝ) * sign (bitAt i ω)) := by
    rw [← sum_mul, sum_card_missSet, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact two_mul_pr_missed_le i (fun k => (θ (List.ofFn k) : ℝ)) fun k => abs_le.2 (θ _).2
  have h4 : (1 - 2 * c) * ∑ ω, w ω *
      ∑ i ∈ range T, (1 - (θ (List.ofFn (past bitAt i ω)) : ℝ) * sign (bitAt i ω)) ≤
      expectedGap c θ P := by
    rw [hE, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have := mul_le_mul_of_nonneg_left (h2 ω) (H.nonneg ω)
    calc _ = _ := by ring
      _ ≤ _ := this
  rw [← sum_mul] at h3
  have hc' : 0 ≤ 1 - 2 * c := by linarith [hc.2]
  have h5 := mul_le_mul_of_nonneg_left (h3.trans' (mul_le_mul_of_nonneg_right h1 two_pos.le)) hc'
  calc _ = (1 - 2 * c) * ((rate T ρ - 9.4) * 2) := by ring
    _ ≤ _ := h5.trans h4

end PairwiseFairSolventTradingGapSynthesis
