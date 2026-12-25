/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.SecondMoment

/-! # The mistakes of the best guess

The best guess of a bit from the earlier bits, its mistakes, and the two facts of Step 1 of the written proof:
the expected loss of any position is at least twice the probability of a mistake, and the set of mistakes
determines the bits. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

variable {Ω : Type} [Fintype Ω]

/-- The bits before the index `i`. -/
def past (x : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) : Fin i → Bool := fun s => x s ω

/-- The sum of the signs of the bit `i`, with the weights `w`, over all outcomes with the past `k`. -/
noncomputable def drift (w : Ω → ℝ) (x : ℕ → Ω → Bool) (i : ℕ) (k : Fin i → Bool) : ℝ :=
  ∑ ω, if past x i ω = k then w ω * sign (x i ω) else 0

open Classical in
/-- The best guess of the bit `i` after the past `k`: up if and only if the drift is nonnegative. -/
noncomputable def guess (w : Ω → ℝ) (x : ℕ → Ω → Bool) (i : ℕ) (k : Fin i → Bool) : Bool :=
  decide (0 ≤ drift w x i k)

/-- The bit `i` differs from its best guess. -/
def Missed (w : Ω → ℝ) (x : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) : Prop := x i ω ≠ guess w x i (past x i ω)

open Classical in
/-- The indices below `n` at which the best guess is wrong. -/
noncomputable def missSet (w : Ω → ℝ) (x : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) : Finset ℕ :=
  (range n).filter fun i => Missed w x i ω

theorem mem_missSet {w : Ω → ℝ} {x : ℕ → Ω → Bool} {n i : ℕ} {ω : Ω} :
    i ∈ missSet w x n ω ↔ i < n ∧ Missed w x i ω := by
  classical
  rw [missSet, mem_filter, mem_range]

theorem missSet_mono (w : Ω → ℝ) (x : ℕ → Ω → Bool) {m n : ℕ} (h : m ≤ n) (ω : Ω) :
    missSet w x m ω ⊆ missSet w x n ω := fun i hi => by
  rw [mem_missSet] at hi ⊢; exact ⟨hi.1.trans_le h, hi.2⟩

/-- The last remark of Step 1 of the written proof, used to count prefixes. -/
theorem bits_eq_of_missSet_eq {w : Ω → ℝ} {x : ℕ → Ω → Bool} {n : ℕ} {ω ω' : Ω}
    (h : missSet w x n ω = missSet w x n ω') (i : ℕ) (hi : i < n) : x i ω = x i ω' := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hp : past x i ω = past x i ω' := funext fun s => ih s s.2 (s.2.trans hi)
    have hm : Missed w x i ω ↔ Missed w x i ω' := by
      have h1 := Finset.ext_iff.1 h i
      rw [mem_missSet, mem_missSet] at h1
      exact ⟨fun h' => (h1.1 ⟨hi, h'⟩).2, fun h' => (h1.2 ⟨hi, h'⟩).2⟩
    unfold Missed at hm
    rw [hp] at hm
    revert hm
    cases x i ω <;> cases x i ω' <;> cases guess w x i (past x i ω') <;> simp

theorem sum_past (w : Ω → ℝ) (x : ℕ → Ω → Bool) (i : ℕ) (G : (Fin i → Bool) → ℝ) :
    ∑ ω, G (past x i ω) * (w ω * sign (x i ω)) = ∑ k, G k * drift w x i k := by
  simp only [drift, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

/-- The bound of Step 1 of the written proof at one date. -/
theorem two_mul_pr_missed_le {w : Ω → ℝ} {x : ℕ → Ω → Bool} (i : ℕ) (G : (Fin i → Bool) → ℝ)
    (hG : ∀ k, |G k| ≤ 1) :
    2 * pr w (Missed w x i) ≤ ∑ ω, w ω * (1 - G (past x i ω) * sign (x i ω)) := by
  have h1 : 2 * pr w (Missed w x i) =
      ∑ ω, w ω * (1 - sign (guess w x i (past x i ω)) * sign (x i ω)) := by
    rw [pr, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    unfold Missed
    cases x i ω <;> cases guess w x i (past x i ω) <;> norm_num [sign] <;> ring
  have h2 : ∑ ω, w ω * (1 - G (past x i ω) * sign (x i ω)) - 2 * pr w (Missed w x i) =
      ∑ k, (sign (guess w x i k) - G k) * drift w x i k := by
    rw [h1, ← sum_sub_distrib, ← sum_past w x i fun k => sign (guess w x i k) - G k]
    exact sum_congr rfl fun ω _ => by ring
  have h3 : 0 ≤ ∑ k, (sign (guess w x i k) - G k) * drift w x i k := by
    refine sum_nonneg fun k _ => ?_
    have hk := abs_le.1 (hG k)
    by_cases h : 0 ≤ drift w x i k
    · have : guess w x i k = true := by simp [guess, h]
      rw [this]
      exact mul_nonneg (by simp [sign]; linarith) h
    · have : guess w x i k = false := by simp [guess, h]
      rw [this]
      exact mul_nonneg_of_nonpos_of_nonpos (by simp [sign]; linarith) (by linarith)
  linarith

/-- Needed to sum the bound of Step 1 over the dates. -/
theorem sum_card_missSet (w : Ω → ℝ) (x : ℕ → Ω → Bool) (n : ℕ) :
    ∑ ω, w ω * ((missSet w x n ω).card : ℝ) = ∑ i ∈ range n, pr w (Missed w x i) := by
  classical
  unfold pr
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [missSet, card_filter]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

end PairwiseFairSolventTradingGapSynthesis
