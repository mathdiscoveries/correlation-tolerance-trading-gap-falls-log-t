/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.Gain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Signs that are nearly orthogonal to finitely many vectors

Hoeffding's inequality for sums of fair signs, proved by counting, and the choice of one sign vector that is
nearly orthogonal to every vector of a finite family (used in Claim H of the written proof). -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset Real

/-- The exponential moment in Hoeffding's inequality, used in Claim H. -/
theorem sum_exp_signs_le {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    ∑ g : ι → Bool, exp (∑ i, sign (g i) * a i) ≤ 2 ^ Fintype.card ι * exp ((∑ i, a i ^ 2) / 2) := by
  have h1 : ∑ g : ι → Bool, exp (∑ i, sign (g i) * a i) = ∏ i, ∑ b : Bool, exp (sign b * a i) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    exact sum_congr rfl fun g _ => exp_sum _ _
  rw [h1]
  calc ∏ i, ∑ b : Bool, exp (sign b * a i) ≤ ∏ i, 2 * exp (a i ^ 2 / 2) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le) fun i _ => ?_
        have := cosh_le_exp_half_sq (a i)
        rw [cosh_eq] at this
        simp only [Fintype.sum_bool, sign, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul]
        linarith
    _ = 2 ^ Fintype.card ι * exp ((∑ i, a i ^ 2) / 2) := by
        rw [prod_mul_distrib, prod_const, card_univ, ← exp_sum, sum_div]

/-- The union bound over the conditions of Claim H. -/
theorem exists_signs {ι J : Type} [Fintype ι] [DecidableEq ι] (s : Finset J) (c : J → ι → ℝ) {V l : ℝ}
    (hV : 0 < V) (hc : ∀ k ∈ s, ∑ i, c k i ^ 2 ≤ V)
    (hs : 2 * (s.card : ℝ) * exp (-(l ^ 2 / (2 * V))) < 1) (hl : 0 < l) :
    ∃ g : ι → Bool, ∀ k ∈ s, |∑ i, sign (g i) * c k i| ≤ l := by
  by_contra hcon
  push Not at hcon
  set t := l / V with ht
  have ht0 : 0 < t := div_pos hl hV
  have hb : ∀ e : ℝ, e ^ 2 = 1 → ∀ k ∈ s, ∑ g : ι → Bool, exp (e * t * ∑ i, sign (g i) * c k i - t * l) ≤
      2 ^ Fintype.card ι * exp (-(l ^ 2 / (2 * V))) := fun e he k hk => by
    have h := sum_exp_signs_le fun i => e * t * c k i
    have h2 : (∑ i, (e * t * c k i) ^ 2) / 2 ≤ t ^ 2 * V / 2 := by
      have : ∑ i, (e * t * c k i) ^ 2 = t ^ 2 * ∑ i, c k i ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_pow, mul_pow, he, one_mul]
      rw [this]
      have := mul_le_mul_of_nonneg_left (hc k hk) (sq_nonneg t)
      linarith
    calc ∑ g : ι → Bool, exp (e * t * ∑ i, sign (g i) * c k i - t * l)
        = (∑ g : ι → Bool, exp (∑ i, sign (g i) * (e * t * c k i))) * exp (-(t * l)) := by
          rw [sum_mul]
          refine sum_congr rfl fun g _ => ?_
          rw [← exp_add, mul_sum, sub_eq_add_neg]
          congr 2
          exact sum_congr rfl fun i _ => by ring
      _ ≤ 2 ^ Fintype.card ι * exp (t ^ 2 * V / 2) * exp (-(t * l)) :=
          mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 h2)
            (by positivity))) (exp_pos _).le
      _ = 2 ^ Fintype.card ι * exp (-(l ^ 2 / (2 * V))) := by
          rw [mul_assoc, ← exp_add]
          congr 2
          rw [ht]; field_simp; ring
  have hone : ∀ g : ι → Bool, (1 : ℝ) ≤ ∑ k ∈ s, (exp (1 * t * ∑ i, sign (g i) * c k i - t * l) +
      exp (-1 * t * ∑ i, sign (g i) * c k i - t * l)) := fun g => by
    obtain ⟨k, hk, hkl⟩ := hcon g
    refine le_trans ?_ (single_le_sum (f := fun k => exp (1 * t * ∑ i, sign (g i) * c k i - t * l) +
      exp (-1 * t * ∑ i, sign (g i) * c k i - t * l)) (fun _ _ => by positivity) hk)
    rcases lt_abs.1 hkl with h | h
    · have := mul_lt_mul_of_pos_left h ht0
      have := one_le_exp (x := 1 * t * ∑ i, sign (g i) * c k i - t * l) (by linarith)
      linarith [exp_pos (-1 * t * ∑ i, sign (g i) * c k i - t * l)]
    · have := mul_lt_mul_of_pos_left h ht0
      have := one_le_exp (x := -1 * t * ∑ i, sign (g i) * c k i - t * l) (by linarith)
      linarith [exp_pos (1 * t * ∑ i, sign (g i) * c k i - t * l)]
  have htot := sum_le_sum fun g (_ : g ∈ (univ : Finset (ι → Bool))) => hone g
  rw [sum_comm] at htot
  have hle : ∑ k ∈ s, ∑ g : ι → Bool, (exp (1 * t * ∑ i, sign (g i) * c k i - t * l) +
      exp (-1 * t * ∑ i, sign (g i) * c k i - t * l)) ≤
      ∑ k ∈ s, 2 * (2 ^ Fintype.card ι * exp (-(l ^ 2 / (2 * V)))) :=
    sum_le_sum fun k hk => by
      rw [sum_add_distrib]
      linarith [hb 1 (by norm_num) k hk, hb (-1) (by norm_num) k hk]
  rw [sum_const, nsmul_eq_mul] at hle
  have hcard : ∑ _g : ι → Bool, (1 : ℝ) = 2 ^ Fintype.card ι := by simp
  rw [hcard] at htot
  have hp : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have := mul_lt_mul_of_pos_left hs hp
  linarith

end PairwiseFairSolventTradingGapSynthesis
