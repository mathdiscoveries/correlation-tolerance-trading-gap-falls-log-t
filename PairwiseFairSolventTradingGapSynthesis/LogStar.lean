/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.Defs

/-! # The iterated logarithm

The iterated logarithm is well defined on the real numbers, and `log*(2^x) = 1 + log* x` for `x > 0`. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Real

/-- The induction on the integer part that makes `logStar` well defined. -/
theorem exists_iterate_logb_le_one (n : ℕ) :
    ∀ x : ℝ, x ≤ n + 1 → ∃ k : ℕ, (Real.logb 2)^[k] x ≤ 1 := by
  induction n with
  | zero => exact fun x hx => ⟨0, by simpa using hx⟩
  | succ n ih =>
    intro x hx
    rcases le_or_gt x 1 with h1 | h1
    · exact ⟨0, h1⟩
    · have hlog : Real.logb 2 x ≤ n + 1 := by
        rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
        have hp : ((n + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
          exact_mod_cast Nat.lt_two_pow_self (n := n + 1)
        have he : (2 : ℝ) ^ ((n : ℝ) + 1) = (2 : ℝ) ^ (n + 1) := by
          rw [← Real.rpow_natCast]; push_cast; rfl
        rw [he]
        exact hx.trans hp
      obtain ⟨k, hk⟩ := ih _ hlog
      exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

/-- Needed to use `Nat.sInf_mem` for `logStar`. -/
theorem logStar_nonempty (x : ℝ) : {k : ℕ | (Real.logb 2)^[k] x ≤ 1}.Nonempty := by
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact exists_iterate_logb_le_one n x (by linarith)

theorem iterate_logStar_le_one (x : ℝ) : (Real.logb 2)^[logStar x] x ≤ 1 :=
  Nat.sInf_mem (logStar_nonempty x)

theorem logStar_le {x : ℝ} {k : ℕ} (h : (Real.logb 2)^[k] x ≤ 1) : logStar x ≤ k :=
  Nat.sInf_le h

theorem logStar_eq_zero {x : ℝ} (h : x ≤ 1) : logStar x = 0 :=
  Nat.le_zero.1 (logStar_le (k := 0) h)

/-- Needed for both facts about `log*`. -/
theorem logStar_of_one_lt {x : ℝ} (h : 1 < x) : logStar x = logStar (Real.logb 2 x) + 1 := by
  apply le_antisymm
  · refine logStar_le ?_
    rw [Function.iterate_succ_apply]
    exact iterate_logStar_le_one _
  · have h0 : logStar x ≠ 0 := fun h0 => by
      have := iterate_logStar_le_one x
      rw [h0] at this
      exact absurd h (not_lt.2 this)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hm]
    refine Nat.succ_le_succ (logStar_le ?_)
    have := iterate_logStar_le_one x
    rwa [hm, Function.iterate_succ_apply] at this

/-- The second of the two facts about `log*` at the start of the written proof. -/
theorem logStar_two_rpow {x : ℝ} (h : 0 < x) : logStar ((2 : ℝ) ^ x) = logStar x + 1 := by
  rw [logStar_of_one_lt (Real.one_lt_rpow one_lt_two h), Real.logb_rpow two_pos (by norm_num)]

/-- The form of the same fact that needs no case distinction in Claim D. -/
theorem logStar_two_rpow_le (x : ℝ) : logStar ((2 : ℝ) ^ x) ≤ logStar x + 1 := by
  rcases lt_or_ge 0 x with h | h
  · exact (logStar_two_rpow h).le
  · rw [logStar_eq_zero (Real.rpow_le_one_of_one_le_of_nonpos one_le_two h)]; omega

/-- The first of the two facts about `log*` at the start of the written proof. -/
theorem logStar_mono {x y : ℝ} (h : x ≤ y) : logStar x ≤ logStar y := by
  have key : ∀ (k : ℕ) (x y : ℝ), x ≤ y → (Real.logb 2)^[k] y ≤ 1 → logStar x ≤ k := by
    intro k
    induction k with
    | zero => exact fun x y h hy => (logStar_eq_zero (h.trans hy)).le
    | succ k ih =>
      intro x y h hy
      rcases le_or_gt x 1 with h1 | h1
      · rw [logStar_eq_zero h1]; omega
      · rw [logStar_of_one_lt h1]
        exact Nat.succ_le_succ (ih _ _ (Real.logb_le_logb_of_le one_lt_two (by linarith) h)
          (by rwa [Function.iterate_succ_apply] at hy))
  exact key _ x y h (iterate_logStar_le_one y)

private theorem logStar_two_pow {n : ℕ} (h : 0 < n) :
    logStar ((2 : ℝ) ^ n) = logStar (n : ℝ) + 1 := by
  rw [← Real.rpow_natCast]; exact logStar_two_rpow (by exact_mod_cast h)

/-- For every real `x` some iterate of `log₂` at `x` is `≤ 1`, and `logStar x` is the least number of steps. It
is 0 for `x ≤ 1`, and `log* 2 = 1`, `log* 4 = 2`, `log* 16 = 3`, `log* 65536 = 4`. -/
theorem logStar_spec :
    (∀ x : ℝ, (Real.logb 2)^[logStar x] x ≤ 1 ∧ ∀ k : ℕ, (Real.logb 2)^[k] x ≤ 1 → logStar x ≤ k) ∧
    (∀ x : ℝ, x ≤ 1 → logStar x = 0) ∧
    logStar 2 = 1 ∧ logStar 4 = 2 ∧ logStar 16 = 3 ∧ logStar 65536 = 4 := by
  have h2 : logStar 2 = 1 := by
    have := logStar_two_pow one_pos
    rw [Nat.cast_one, logStar_eq_zero le_rfl] at this
    simpa using this
  have h4 : logStar 4 = 2 := by
    have := logStar_two_pow two_pos
    rw [Nat.cast_ofNat, h2] at this
    norm_num at this
    exact this
  have h16 : logStar 16 = 3 := by
    have := logStar_two_pow (n := 4) (by norm_num)
    rw [Nat.cast_ofNat, h4] at this
    norm_num at this
    exact this
  have h65536 : logStar 65536 = 4 := by
    have := logStar_two_pow (n := 16) (by norm_num)
    rw [Nat.cast_ofNat, h16] at this
    norm_num at this
    exact this
  exact ⟨fun x => ⟨iterate_logStar_le_one x, fun _ h => logStar_le h⟩, fun _ h => logStar_eq_zero h,
    h2, h4, h16, h65536⟩

end PairwiseFairSolventTradingGapSynthesis
