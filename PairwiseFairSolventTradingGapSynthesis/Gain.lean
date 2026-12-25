/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Net gains date by date

The recursion of the net gain in the liquidation date, and the bound of the trading gap from below by the
prediction errors (Step 1 of the written proof). -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]

theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

theorem sign_beq (a b : Bool) : sign (a == b) = sign a * sign b := by cases a <;> cases b <;> simp [sign]

theorem netGain_zero (c : ℝ) (v r : ℕ → ℝ) (h : v 0 = 0) : netGain c v r 0 = 0 := by simp [netGain, h]

theorem netGain_succ (c : ℝ) (v r : ℕ → ℝ) (n : ℕ) :
    netGain c v r (n + 1) = netGain c v r n + v (n + 1) * r (n + 1)
      - c * (|v (n + 1) - v n| + |v (n + 1)| - |v n|) := by
  unfold netGain
  rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
  ring

theorem netGain_congr (c : ℝ) {v v' r r' : ℕ → ℝ} {n : ℕ} (hv : ∀ t ≤ n, v t = v' t)
    (hr : ∀ t, 1 ≤ t → t ≤ n → r t = r' t) : netGain c v r n = netGain c v' r' n := by
  unfold netGain
  have h1 : ∑ t ∈ Icc 1 n, v t * r t = ∑ t ∈ Icc 1 n, v' t * r' t :=
    sum_congr rfl fun t ht => by
      rw [mem_Icc] at ht
      rw [hv t ht.2, hr t ht.1 ht.2]
  have h2 : ∑ t ∈ Icc 1 n, |v t - v (t - 1)| = ∑ t ∈ Icc 1 n, |v' t - v' (t - 1)| :=
    sum_congr rfl fun t ht => by
      rw [mem_Icc] at ht
      rw [hv t ht.2, hv (t - 1) (by omega)]
  rw [h1, h2, hv n le_rfl]

/-- Inequality (1) of the written proof, with the slack that the induction needs. -/
theorem gap_ge_errors_aux {c : ℝ} (hc : 0 ≤ c) {v r : ℕ → ℝ} (hv0 : v 0 = 0) (hr0 : r 0 = 0) (n : ℕ)
    (hv : ∀ t ≤ n, |v t| ≤ 1) (hr : ∀ t, 1 ≤ t → t ≤ n → r t = 1 ∨ r t = -1) :
    (1 - 2 * c) * ∑ t ∈ Icc 1 n, |r t - v t| + c * (|r n - v n| - |r n| + |v n|) ≤
      netGain c r r n - netGain c v r n := by
  induction n with
  | zero => simp [netGain, hv0, hr0]
  | succ n ih =>
    have ih := ih (fun t ht => hv t (by omega)) fun t h1 h2 => hr t h1 (by omega)
    rw [netGain_succ, netGain_succ, sum_Icc_succ_top (by omega)]
    have h1 := hv (n + 1) le_rfl
    have h2 := hr (n + 1) (by omega) le_rfl
    have h3 : |r (n + 1) - r n| ≤ |v (n + 1) - v n| + |r (n + 1) - v (n + 1)| + |r n - v n| := by
      have := abs_add_three (v (n + 1) - v n) (r (n + 1) - v (n + 1)) (v n - r n)
      rw [abs_sub_comm (v n)] at this
      calc |r (n + 1) - r n| = |v (n + 1) - v n + (r (n + 1) - v (n + 1)) + (v n - r n)| := by
            congr 1; ring
        _ ≤ _ := this
    have h4 : |r (n + 1) - v (n + 1)| = r (n + 1) * r (n + 1) - v (n + 1) * r (n + 1) := by
      rw [abs_le] at h1
      rcases h2 with h | h <;> rw [h]
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith)]; ring
    have h5 := mul_nonneg hc (sub_nonneg.2 h3)
    rw [h4] at h5 ⊢
    linarith

/-- Inequality (1) of the written proof. -/
theorem gap_ge_errors {c : ℝ} (hc : 0 ≤ c) {v r : ℕ → ℝ} (hv0 : v 0 = 0) (hr0 : r 0 = 0) (n : ℕ)
    (hv : ∀ t ≤ n, |v t| ≤ 1) (hr : ∀ t, 1 ≤ t → t ≤ n → r t = 1 ∨ r t = -1) :
    (1 - 2 * c) * ∑ t ∈ Icc 1 n, |r t - v t| ≤ netGain c r r n - netGain c v r n := by
  have h := gap_ge_errors_aux hc hv0 hr0 n hv hr
  have h1 : |r n| ≤ |r n - v n| + |v n| := by
    calc |r n| = |r n - v n + v n| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have := mul_nonneg hc (show 0 ≤ |r n - v n| - |r n| + |v n| by linarith)
  linarith

theorem position_zero (θ : Rule) (x : List Bool) : position θ x 0 = 0 := by simp [position]

theorem abs_position_le (θ : Rule) (x : List Bool) (t : ℕ) : |position θ x t| ≤ 1 := by
  unfold position
  split_ifs
  · simp
  · exact abs_le.2 (θ _).2

theorem move_zero (x : List Bool) : move x 0 = 0 := by simp [move]

theorem move_succ (x : List Bool) (i : ℕ) (h : i < x.length) : move x (i + 1) = sign x[i] := by
  simp [move, h]

theorem sum_Icc_one_eq (f : ℕ → ℝ) (n : ℕ) : ∑ t ∈ Icc 1 n, f t = ∑ i ∈ range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- Inequality (1) of the written proof for a rule on a prefix, with the dates counted from 0. -/
theorem tradingGap_ge {c : ℝ} (hc : 0 ≤ c) (θ : Rule) (x : List Bool) :
    (1 - 2 * c) * ∑ i ∈ range x.length, (1 - θ (x.take i) * move x (i + 1)) ≤ tradingGap c θ x := by
  have hm : ∀ t, 1 ≤ t → t ≤ x.length → move x t = 1 ∨ move x t = -1 := fun t h1 h2 => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [move_succ x i (by omega)]
    exact sign_cases _
  have h := gap_ge_errors hc (position_zero θ x) (move_zero x) x.length
    (fun t _ => abs_position_le θ x t) hm
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [sum_Icc_one_eq]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have h1 : position θ x (i + 1) = θ (x.take i) := by simp [position]
  have h2 := abs_le.1 (abs_position_le θ x (i + 1))
  rw [h1] at h2 ⊢
  rcases hm (i + 1) (by omega) (by omega) with h | h <;> rw [h]
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith)]; ring

theorem tradingGap_nonneg {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) (θ : Rule) (x : List Bool) :
    0 ≤ tradingGap c θ x := by
  have hm : ∀ t, 1 ≤ t → t ≤ x.length → move x t = 1 ∨ move x t = -1 := fun t h1 h2 => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [move_succ x i (by omega)]
    exact sign_cases _
  refine le_trans (mul_nonneg (by linarith [hc.2]) (sum_nonneg fun _ _ => abs_nonneg _))
    (gap_ge_errors hc.1 (position_zero θ x) (move_zero x) x.length
      (fun t _ => abs_position_le θ x t) hm)

end PairwiseFairSolventTradingGapSynthesis
