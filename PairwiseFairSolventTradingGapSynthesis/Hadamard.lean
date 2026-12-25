/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.Gain
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Hadamard sign tables

Sign tables of size `2^k` with orthogonal rows and a constant row 0. They play the role of the characters
`⟨b, z⟩` in the first phase of the written proof. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

/-- The rows `H 0, …, H (N - 1)` of signs of length `N` are orthogonal, and the row 0 is constantly `+1`. -/
def IsHadamard (N : ℕ) (H : ℕ → Fin N → Bool) : Prop :=
  (∀ z, H 0 z = true) ∧
    ∀ b b' : ℕ, b < N → b' < N → b ≠ b' → ∑ z, sign (H b z) * sign (H b' z) = 0

theorem exists_isHadamard (k : ℕ) : ∃ H, IsHadamard (2 ^ k) H := by
  induction k with
  | zero => exact ⟨fun _ _ => true, fun _ => rfl, fun b b' h h' hb => by simp at h h'; omega⟩
  | succ k ih =>
    obtain ⟨H, h0, hH⟩ := ih
    rw [pow_succ]
    refine ⟨fun b z => H (b / 2) (finProdFinEquiv.symm z).1 ==
      !(decide (b % 2 = 1) && decide ((finProdFinEquiv.symm z).2 = 1)), fun z => by simp [h0],
      fun b b' hb hb' hne => ?_⟩
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, sign_beq, Fintype.sum_prod_type]
    have hfac : ∀ (z : Fin (2 ^ k)) (e : Fin 2),
        sign (H (b / 2) z) * sign (!(decide (b % 2 = 1) && decide (e = 1))) *
          (sign (H (b' / 2) z) * sign (!(decide (b' % 2 = 1) && decide (e = 1)))) =
        sign (H (b / 2) z) * sign (H (b' / 2) z) *
          (sign (!(decide (b % 2 = 1) && decide (e = 1))) *
            sign (!(decide (b' % 2 = 1) && decide (e = 1)))) := fun z e => by ring
    simp only [hfac, ← mul_sum, ← sum_mul]
    by_cases h : b / 2 = b' / 2
    · have h2 : ∑ e : Fin 2, sign (!(decide (b % 2 = 1) && decide (e = 1))) *
          sign (!(decide (b' % 2 = 1) && decide (e = 1))) = 0 := by
        rcases Nat.mod_two_eq_zero_or_one b with h3 | h3 <;>
          rcases Nat.mod_two_eq_zero_or_one b' with h4 | h4
        · omega
        · simp [Fin.sum_univ_two, h3, h4, sign]
        · simp [Fin.sum_univ_two, h3, h4, sign]
        · omega
      rw [h2, mul_zero]
    · rw [hH _ _ (by omega) (by omega) h, zero_mul]

end PairwiseFairSolventTradingGapSynthesis
