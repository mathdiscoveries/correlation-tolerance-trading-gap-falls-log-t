/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.Gain

/-! # Gain and gap along one path of the construction

The path has eight seed dates without a position, twelve warm-up dates with correct predictions, and then
triples of dates. In a triple either all three predictions are correct, or the position is constant and only the
middle prediction is wrong. This file bounds the net gain from below and the gap to the clairvoyant benchmark
from above (Steps 10 and 11 of the written proof). Dates are counted from 0. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

/-- The position coded by an optional bit: 0 for `none`, `+1` for `some true`, `-1` for `some false`. -/
def optSign (o : Option Bool) : ℝ := o.elim 0 sign

/-- The sequence `f` moved by one date, with the value 0 at the date 0. -/
def dated (f : ℕ → ℝ) (t : ℕ) : ℝ := if t = 0 then 0 else f (t - 1)

/-- The form of a path with moves `r` and positions `p`: seeds, warm-up and `m` triples. -/
structure PathOK (m : ℕ) (r : ℕ → Bool) (p : ℕ → Option Bool) : Prop where
  seed : ∀ i < 8, p i = none
  warm : ∀ i, 8 ≤ i → i < 20 → p i = some (r i)
  repeats : 4 ≤ ((range 11).filter fun j => r (j + 9) = r (j + 8)).card
  triple : ∀ k < m, (∀ e < 3, p (20 + 3 * k + e) = some (r (20 + 3 * k + e))) ∨
    (p (20 + 3 * k) = some (r (20 + 3 * k)) ∧ r (20 + 3 * k + 1) = (!r (20 + 3 * k)) ∧
      p (20 + 3 * k + 1) = some (r (20 + 3 * k)) ∧ r (20 + 3 * k + 2) = r (20 + 3 * k) ∧
      p (20 + 3 * k + 2) = some (r (20 + 3 * k)))

/-- The number of wrong predictions before the date `n`, not counting the eight seed dates. -/
def misses (r : ℕ → Bool) (p : ℕ → Option Bool) (n : ℕ) : ℕ :=
  ((range n).filter fun i => 8 ≤ i ∧ p i ≠ some (r i)).card

theorem misses_succ (r : ℕ → Bool) (p : ℕ → Option Bool) (n : ℕ) :
    misses r p (n + 1) = misses r p n + if 8 ≤ n ∧ p n ≠ some (r n) then 1 else 0 := by
  unfold misses
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- The net gain of the positions `p` against the moves `r`. -/
noncomputable def pathGain (c : ℝ) (r : ℕ → Bool) (p : ℕ → Option Bool) (n : ℕ) : ℝ :=
  netGain c (dated fun i => optSign (p i)) (dated fun i => sign (r i)) n

theorem pathGain_zero (c : ℝ) (r : ℕ → Bool) (p : ℕ → Option Bool) : pathGain c r p 0 = 0 :=
  netGain_zero _ _ _ (by simp [dated])

theorem pathGain_one (c : ℝ) (r : ℕ → Bool) (p : ℕ → Option Bool) :
    pathGain c r p 1 = optSign (p 0) * sign (r 0) - c * (2 * |optSign (p 0)|) := by
  rw [pathGain, netGain_succ, ← pathGain, pathGain_zero]
  simp only [dated, zero_add, one_ne_zero, ite_false, Nat.sub_self, ite_true, sub_zero, abs_zero]
  ring

theorem pathGain_succ (c : ℝ) (r : ℕ → Bool) (p : ℕ → Option Bool) (n : ℕ) :
    pathGain c r p (n + 2) = pathGain c r p (n + 1) + optSign (p (n + 1)) * sign (r (n + 1)) -
      c * (|optSign (p (n + 1)) - optSign (p n)| + |optSign (p (n + 1))| - |optSign (p n)|) := by
  rw [pathGain, netGain_succ, ← pathGain]
  simp [dated]

section

variable {c : ℝ} {r : ℕ → Bool} {p : ℕ → Option Bool}

/-- The step for the correct predictions in Step 10 of the written proof. -/
theorem pathGain_hit (hc : c ≤ 1 / 2) {n : ℕ} {a : Bool} (h : p n = some a)
    (h' : p (n + 1) = some (r (n + 1))) :
    pathGain c r p (n + 1) + (if r (n + 1) = a then 1 else 0) ≤ pathGain c r p (n + 2) := by
  rw [pathGain_succ, h, h']
  simp only [optSign, Option.elim]
  cases a <;> cases r (n + 1) <;> norm_num [sign] <;> linarith

theorem pathGain_seed (h : ∀ i < 8, p i = none) : ∀ n ≤ 8, pathGain c r p n = 0
  | 0, _ => pathGain_zero _ _ _
  | 1, _ => by rw [pathGain_one, h 0 (by omega)]; simp [optSign]
  | n + 2, hn => by
    rw [pathGain_succ, pathGain_seed h (n + 1) (by omega), h n (by omega), h (n + 1) (by omega)]
    simp [optSign]

theorem pathGain_nine (h : ∀ i < 8, p i = none) (h8 : p 8 = some (r 8)) :
    pathGain c r p 9 = 1 - 2 * c := by
  rw [pathGain_succ, pathGain_seed h 8 le_rfl, h 7 (by omega), h8]
  simp only [optSign, Option.elim, sign_mul_self, sub_zero, abs_sign, abs_zero]
  ring

theorem pathGain_warm {m : ℕ} (H : PathOK m r p) (hc : c ≤ 1 / 2) : ∀ k ≤ 11,
    (((range k).filter fun j => r (j + 9) = r (j + 8)).card : ℝ) ≤ pathGain c r p (k + 9) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pathGain_nine H.seed (H.warm 8 le_rfl (by omega))]
    simp; linarith
  | succ k ih =>
    intro hk
    have h := pathGain_hit (r := r) hc (H.warm (k + 8) (by omega) (by omega))
      (H.warm (k + 8 + 1) (by omega) (by omega))
    have ih := ih (by omega)
    rw [range_add_one, filter_insert]
    change _ ≤ pathGain c r p (k + 8 + 2)
    change _ ≤ pathGain c r p (k + 8 + 1) at ih
    split_ifs with h1
    · rw [card_insert_of_notMem (by simp)]
      rw [ite_eq_left h1] at h
      push_cast; linarith
    · rw [ite_eq_right h1] at h
      linarith

/-- The induction over the triples in Step 10 of the written proof. -/
theorem pathGain_triples {m : ℕ} (H : PathOK m r p) (hc : c ≤ 1 / 2) : ∀ k ≤ m,
    4 ≤ pathGain c r p (20 + 3 * k) ∧ (k < m → 3 ≤ pathGain c r p (20 + 3 * k + 1) ∧
      3 ≤ pathGain c r p (20 + 3 * k + 2)) := by
  have key : ∀ k < m, 4 ≤ pathGain c r p (20 + 3 * k) → 3 ≤ pathGain c r p (20 + 3 * k + 1) ∧
      3 ≤ pathGain c r p (20 + 3 * k + 2) ∧ 4 ≤ pathGain c r p (20 + 3 * k + 3) := by
    intro k hk h4
    obtain ⟨a, ha⟩ : ∃ a, p (19 + 3 * k) = some a := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ⟨_, H.warm 19 (by omega) (by omega)⟩
      · have he : 19 + 3 * k = 20 + 3 * (k - 1) + 2 := by omega
        rw [he]
        rcases H.triple (k - 1) (by omega) with h | h
        · exact ⟨_, h 2 (by omega)⟩
        · exact ⟨_, h.2.2.2.2⟩
    have e0 : 20 + 3 * k = 19 + 3 * k + 1 := by omega
    rcases H.triple k hk with h | ⟨h0, hr1, h1, hr2, h2⟩
    · have s1 := pathGain_hit (r := r) hc ha (by rw [← e0]; exact h 0 (by omega))
      have s2 := pathGain_hit (r := r) hc (h 0 (by omega)) (h 1 (by omega))
      have s3 := pathGain_hit (r := r) hc (h 1 (by omega)) (h 2 (by omega))
      rw [← e0] at s1
      have e1 : 19 + 3 * k + 2 = 20 + 3 * k + 1 := by omega
      rw [e1] at s1
      simp only [add_zero] at s1 s2 s3
      have p1 : (0 : ℝ) ≤ if r (20 + 3 * k) = a then 1 else 0 := by split_ifs <;> norm_num
      have p2 : (0 : ℝ) ≤ if r (20 + 3 * k + 1) = r (20 + 3 * k) then 1 else 0 := by
        split_ifs <;> norm_num
      have p3 : (0 : ℝ) ≤ if r (20 + 3 * k + 1 + 1) = r (20 + 3 * k + 1) then 1 else 0 := by
        split_ifs <;> norm_num
      refine ⟨by linarith, by linarith, by
        change 4 ≤ pathGain c r p (20 + 3 * k + 1 + 2); linarith⟩
    · have s1 := pathGain_hit (r := r) hc ha (by rw [← e0]; exact h0)
      rw [← e0] at s1
      have e1 : 19 + 3 * k + 2 = 20 + 3 * k + 1 := by omega
      rw [e1] at s1
      have p1 : (0 : ℝ) ≤ if r (20 + 3 * k) = a then 1 else 0 := by split_ifs <;> norm_num
      have s2 := pathGain_succ c r p (20 + 3 * k)
      have s3 := pathGain_succ c r p (20 + 3 * k + 1)
      rw [h0, h1, hr1, sign_not] at s2
      rw [h1, show 20 + 3 * k + 1 + 1 = 20 + 3 * k + 2 from rfl, h2, hr2] at s3
      simp only [optSign, Option.elim, sub_self, abs_zero, zero_add, mul_zero, sub_zero, mul_neg,
        sign_mul_self] at s2 s3
      refine ⟨by linarith, by linarith, by
        change 4 ≤ pathGain c r p (20 + 3 * k + 1 + 2); linarith⟩
  intro k
  induction k with
  | zero =>
    intro _
    have h20 : 4 ≤ pathGain c r p 20 := by
      have h := pathGain_warm H hc 11 le_rfl
      have h4 : (4 : ℝ) ≤ (((range 11).filter fun j => r (j + 9) = r (j + 8)).card : ℝ) := by
        exact_mod_cast H.repeats
      exact h4.trans h
    exact ⟨h20, fun h => ⟨(key 0 h h20).1, (key 0 h h20).2.1⟩⟩
  | succ k ih =>
    intro hk
    have h := (key k (by omega) (ih (by omega)).1).2.2
    have h' : 4 ≤ pathGain c r p (20 + 3 * (k + 1)) := h
    exact ⟨h', fun h1 => ⟨(key _ h1 h').1, (key _ h1 h').2.1⟩⟩

/-- Step 10 of the written proof on one path. -/
theorem pathGain_solvent {m : ℕ} (H : PathOK m r p) (hc : c ≤ 1 / 2) {n : ℕ}
    (hn : n ≤ 20 + 3 * m) : 0 ≤ pathGain c r p n ∧ (20 ≤ n → 3 ≤ pathGain c r p n) := by
  rcases lt_or_ge n 20 with h | h
  · refine ⟨?_, fun h' => absurd h' (by omega)⟩
    rcases le_or_gt n 8 with h8 | h8
    · rw [pathGain_seed H.seed n h8]
    · have := pathGain_warm H hc (n - 9) (by omega)
      rw [show n - 9 + 9 = n by omega] at this
      exact le_trans (Nat.cast_nonneg _) this
  · obtain ⟨k, e, he, rfl⟩ : ∃ k e, e < 3 ∧ n = 20 + 3 * k + e :=
      ⟨(n - 20) / 3, (n - 20) % 3, Nat.mod_lt _ (by omega), by omega⟩
    have h3 : 3 ≤ pathGain c r p (20 + 3 * k + e) := by
      have hk := pathGain_triples H hc k (by omega)
      interval_cases e
      · simp only [add_zero]; linarith [hk.1]
      · exact (hk.2 (by omega)).1
      · exact (hk.2 (by omega)).2
    exact ⟨by linarith, fun _ => h3⟩

/-- The gap between the clairvoyant positions and the positions `p` along the path. -/
noncomputable def pathGap (c : ℝ) (r : ℕ → Bool) (p : ℕ → Option Bool) (n : ℕ) : ℝ :=
  pathGain c r (fun i => some (r i)) n - pathGain c r p n

theorem pathGap_succ (n : ℕ) : pathGap c r p (n + 2) = pathGap c r p (n + 1) +
    (1 - optSign (p (n + 1)) * sign (r (n + 1))) -
      c * (|sign (r (n + 1)) - sign (r n)| -
        (|optSign (p (n + 1)) - optSign (p n)| + |optSign (p (n + 1))| - |optSign (p n)|)) := by
  rw [pathGap, pathGain_succ, pathGain_succ, pathGap]
  simp only [optSign, Option.elim, sign_mul_self, abs_sign]
  ring

theorem pathGap_seed (h : ∀ i < 8, p i = none) (hc0 : 0 ≤ c) : ∀ n < 8,
    pathGap c r p (n + 1) ≤ n + 1 - 2 * c
  | 0, _ => by
    rw [pathGap, pathGain_one, pathGain_one, h 0 (by omega)]
    simp only [optSign, Option.elim, sign_mul_self, abs_sign, abs_zero]
    norm_num
    linarith
  | n + 1, hn => by
    have ih := pathGap_seed h hc0 n (by omega)
    rw [pathGap_succ, h n (by omega), h (n + 1) (by omega)]
    have := mul_nonneg hc0 (abs_nonneg (sign (r (n + 1)) - sign (r n)))
    simp only [optSign, Option.elim, abs_zero, sub_zero, add_zero, zero_mul]
    push_cast; linarith

/-- The step for the correct predictions in Step 11 of the written proof. -/
theorem pathGap_hit {n : ℕ} (h : p n = some (r n)) (h' : p (n + 1) = some (r (n + 1))) :
    pathGap c r p (n + 2) = pathGap c r p (n + 1) := by
  rw [pathGap_succ, h, h']
  simp only [optSign, Option.elim, sign_mul_self, abs_sign]
  ring

theorem pathGap_warm {m : ℕ} (H : PathOK m r p) (hc0 : 0 ≤ c) : ∀ k ≤ 11, pathGap c r p (k + 9) ≤ 8 := by
  intro k
  induction k with
  | zero =>
    intro _
    have h := pathGap_seed (r := r) H.seed hc0 7 (by omega)
    rw [pathGap_succ, H.seed 7 (by omega), H.warm 8 le_rfl (by omega)]
    have := mul_nonneg hc0 (abs_nonneg (sign (r 8) - sign (r 7)))
    simp only [optSign, Option.elim, abs_zero, sub_zero, sign_mul_self, abs_sign]
    norm_num at h ⊢
    linarith
  | succ k ih =>
    intro hk
    have h := pathGap_hit (c := c) (H.warm (k + 8) (by omega) (by omega))
      (H.warm (k + 8 + 1) (by omega) (by omega))
    change pathGap c r p (k + 8 + 2) ≤ 8
    rw [h]; exact ih (by omega)

theorem misses_seed (n : ℕ) (hn : n ≤ 20) {m : ℕ} (H : PathOK m r p) : misses r p n = 0 := by
  rw [misses, card_eq_zero, filter_eq_empty_iff]
  intro i hi h
  exact h.2 (H.warm i h.1 (by rw [mem_range] at hi; omega))

theorem pathGap_triples {m : ℕ} (H : PathOK m r p) (hc0 : 0 ≤ c) : ∀ k ≤ m,
    pathGap c r p (20 + 3 * k) ≤ 8 + 2 * (1 - 2 * c) * misses r p (20 + 3 * k) ∧
    (k < m → ∀ e < 3, pathGap c r p (20 + 3 * k + e) ≤
      8 + 2 * c + 2 * (1 - 2 * c) * misses r p (20 + 3 * k + e)) := by
  have key : ∀ k < m, pathGap c r p (20 + 3 * k) ≤ 8 + 2 * (1 - 2 * c) * misses r p (20 + 3 * k) →
      pathGap c r p (20 + 3 * k + 1) ≤ 8 + 2 * (1 - 2 * c) * misses r p (20 + 3 * k + 1) ∧
      pathGap c r p (20 + 3 * k + 2) ≤ 8 + 2 * c + 2 * (1 - 2 * c) * misses r p (20 + 3 * k + 2) ∧
      pathGap c r p (20 + 3 * k + 3) ≤ 8 + 2 * (1 - 2 * c) * misses r p (20 + 3 * k + 3) := by
    intro k hk hG
    have ha : p (19 + 3 * k) = some (r (19 + 3 * k)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact H.warm 19 (by omega) (by omega)
      · have he : 19 + 3 * k = 20 + 3 * (k - 1) + 2 := by omega
        rw [he]
        rcases H.triple (k - 1) (by omega) with h | h
        · exact h 2 (by omega)
        · rw [h.2.2.2.2, h.2.2.2.1]
    have e0 : 20 + 3 * k = 19 + 3 * k + 1 := by omega
    have e1 : 19 + 3 * k + 2 = 20 + 3 * k + 1 := by omega
    rcases H.triple k hk with h | ⟨h0, hr1, h1, hr2, h2⟩
    · have s1 := pathGap_hit (c := c) ha (by rw [← e0]; exact h 0 (by omega))
      have s2 := pathGap_hit (c := c) (h 0 (by omega)) (h 1 (by omega))
      have s3 := pathGap_hit (c := c) (h 1 (by omega)) (h 2 (by omega))
      rw [← e0, e1] at s1
      have m1 := misses_succ r p (20 + 3 * k)
      have m2 := misses_succ r p (20 + 3 * k + 1)
      have m3 := misses_succ r p (20 + 3 * k + 2)
      rw [ite_eq_right (fun h' => h'.2 (h 0 (by omega)))] at m1
      rw [ite_eq_right (by simp [h 1 (by omega)])] at m2
      rw [ite_eq_right (by simp [h 2 (by omega)])] at m3
      simp only [add_zero] at m1 m2 m3 s1 s2 s3
      change _ ∧ _ ∧ pathGap c r p (20 + 3 * k + 1 + 2) ≤ _
      rw [s3]
      change _ ∧ _ ∧ pathGap c r p (20 + 3 * k + 2) ≤ _
      rw [s2, s1, m3, show 20 + 3 * k + 2 = 20 + 3 * k + 1 + 1 from rfl, m2, m1]
      exact ⟨hG, by linarith, hG⟩
    · have s1 := pathGap_hit (c := c) ha (by rw [← e0]; exact h0)
      rw [← e0, e1] at s1
      have s2 := pathGap_succ (c := c) (r := r) (p := p) (20 + 3 * k)
      have s3 := pathGap_succ (c := c) (r := r) (p := p) (20 + 3 * k + 1)
      rw [h0, h1, hr1] at s2
      rw [h1, hr1, show 20 + 3 * k + 1 + 1 = 20 + 3 * k + 2 from rfl, h2, hr2] at s3
      have m1 := misses_succ r p (20 + 3 * k)
      have m2 := misses_succ r p (20 + 3 * k + 1)
      have m3 := misses_succ r p (20 + 3 * k + 2)
      rw [ite_eq_right (by simp [h0])] at m1
      rw [ite_eq_left ⟨by omega, by rw [h1, hr1]; cases r (20 + 3 * k) <;> simp⟩] at m2
      rw [ite_eq_right (by simp [h2, hr2])] at m3
      have a1 : |-sign (r (20 + 3 * k)) - sign (r (20 + 3 * k))| = 2 := by
        cases r (20 + 3 * k) <;> norm_num [sign]
      have a2 : |sign (r (20 + 3 * k)) - -sign (r (20 + 3 * k))| = 2 := by
        cases r (20 + 3 * k) <;> norm_num [sign]
      simp only [optSign, Option.elim, sub_self, abs_zero, zero_add, mul_neg, sub_zero, sign_not,
        sign_mul_self, a1, a2] at s2 s3
      simp only [add_zero] at m1 m3
      change _ ∧ _ ∧ pathGap c r p (20 + 3 * k + 1 + 2) ≤ _
      rw [s3, m3, s2, s1, show 20 + 3 * k + 2 = 20 + 3 * k + 1 + 1 from rfl, m2, m1]
      push_cast
      exact ⟨hG, by linarith, by linarith⟩
  intro k
  induction k with
  | zero =>
    intro _
    have h20 : pathGap c r p (20 + 3 * 0) ≤ 8 + 2 * (1 - 2 * c) * misses r p (20 + 3 * 0) := by
      have := misses_seed (r := r) (p := p) 20 le_rfl H
      simp only [mul_zero, add_zero, this, Nat.cast_zero]
      exact pathGap_warm H hc0 11 le_rfl
    refine ⟨h20, fun h e he => ?_⟩
    have := key 0 h h20
    interval_cases e
    · simp only [add_zero] at h20 ⊢; linarith
    · linarith [this.1]
    · exact this.2.1
  | succ k ih =>
    intro hk
    have h : pathGap c r p (20 + 3 * (k + 1)) ≤ 8 + 2 * (1 - 2 * c) * misses r p (20 + 3 * (k + 1)) :=
      (key k (by omega) (ih (by omega)).1).2.2
    refine ⟨h, fun h1 e he => ?_⟩
    have := key _ h1 h
    interval_cases e
    · simp only [add_zero] at h ⊢; linarith
    · linarith [this.1]
    · exact this.2.1

/-- Inequality (7) of the written proof, at every date of the path. -/
theorem pathGap_le {m : ℕ} (H : PathOK m r p) (hc0 : 0 ≤ c) {n : ℕ}
    (hn : n ≤ 20 + 3 * m) : pathGap c r p n ≤ 8 + 2 * c + 2 * (1 - 2 * c) * misses r p n := by
  rcases lt_or_ge n 20 with h | h
  · rw [misses_seed n h.le H]
    rcases le_or_gt n 8 with h8 | h8
    · rcases Nat.eq_zero_or_pos n with rfl | h0
      · rw [pathGap, pathGain_zero, pathGain_zero]; norm_num; linarith
      · have := pathGap_seed (r := r) H.seed hc0 (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega] at this
        have h' : ((n - 1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (by omega : n - 1 ≤ 7)
        norm_num; linarith
    · have := pathGap_warm H hc0 (n - 9) (by omega)
      rw [show n - 9 + 9 = n by omega] at this
      norm_num; linarith
  · obtain ⟨k, e, he, rfl⟩ : ∃ k e, e < 3 ∧ n = 20 + 3 * k + e :=
      ⟨(n - 20) / 3, (n - 20) % 3, Nat.mod_lt _ (by omega), by omega⟩
    have hk := pathGap_triples H hc0 k (by omega)
    rcases Nat.eq_zero_or_pos e with rfl | h0
    · simp only [add_zero]; linarith [hk.1]
    · exact hk.2 (by omega) e he

end

end PairwiseFairSolventTradingGapSynthesis
