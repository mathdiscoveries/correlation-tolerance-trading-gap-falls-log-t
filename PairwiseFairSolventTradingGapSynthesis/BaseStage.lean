/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.PhaseOne

/-! # The first twenty dates

The eight seed dates and the twelve warm-up dates (Step 6 of the written proof). The finite facts are decided by
enumeration of the 256 outcomes. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

/-- The moves of the seed and warm-up dates as functions of the state `(u, A, q, z)`. -/
def baseMove (t : ℕ) (k : Coord 2) : Bool :=
  match t with
  | 0 => !k.1.val.testBit 0
  | 1 => !k.1.val.testBit 1
  | 2 => h8 1 k.2.1
  | 3 => h8 2 k.2.1
  | 4 => h8 4 k.2.1
  | 5 => !k.2.2.2.val.testBit 0
  | 6 => !k.2.2.2.val.testBit 1
  | 7 => k.2.2.1 == h8 4 k.2.1
  | t + 8 => h8 (Fin.ofNat 8 (t / 3)) k.2.1 ==
      ((!(k.2.2.2.val.testBit 0 ^^ k.2.2.2.val.testBit 1)) == pat (k.1 + Fin.ofNat 4 (t / 3)) (t % 3))

/-- The change of the lowest of the three bits `A`. -/
def flipLow (A : Fin 8) : Fin 8 := if A.val % 2 = 0 then A + 1 else A - 1

/-- The stage of the first twenty dates. -/
def baseStage : Stage where
  Ω := Coord 2
  ne := ⟨(0, 0, true, 0)⟩
  B := 0
  r := baseMove
  p t k := if t < 8 then none else some (baseMove t k)
  abs _ := false
  s k := h8 1 k.2.1
  u k := k.1
  flip k := (k.1, flipLow k.2.1, k.2.2.1, k.2.2.2)

theorem base_repeats : ∀ k : Coord 2,
    4 ≤ ((range 11).filter fun j => baseMove (j + 9) k = baseMove (j + 8) k).card := by
  decide +kernel

theorem base_balanced : ∀ t < 20, (univ.filter fun k => baseMove t k = true).card = 128 := by
  decide +kernel

theorem base_pairs : ∀ t' < 20, ∀ t < t',
    (univ.filter fun k => (baseMove t k == baseMove t' k) = true).card = 128 := by
  decide +kernel

/-- The state read off from the eight seed moves. -/
def decode (m : ℕ → Bool) : Coord 2 :=
  (Fin.ofNat 4 ((if m 0 then 0 else 1) + if m 1 then 0 else 2),
    Fin.ofNat 8 ((if m 2 then 0 else 1) + (if m 3 then 0 else 2) + if m 4 then 0 else 4),
    m 7 == m 4,
    Fin.ofNat 4 ((if m 5 then 0 else 1) + if m 6 then 0 else 2))

theorem decode_base : ∀ k : Coord 2, decode (fun t => baseMove t k) = k := by decide +kernel

theorem base_eq_of_seeds {k k' : Coord 2} (h : ∀ t < 8, baseMove t k = baseMove t k') : k = k' := by
  rw [← decode_base k, ← decode_base k']
  simp only [decode, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem base_good : baseStage.Good where
  path k := by
    refine ⟨fun i hi => ?_, fun i h1 _ => ?_, base_repeats k, fun j hj => ?_⟩
    · simp [baseStage, hi]
    · simp [baseStage, Nat.not_lt.2 h1]
    · simp [baseStage] at hj
  causal t ht k k' h := by
    change (if t < 8 then none else some (baseMove t k)) = if t < 8 then none else some (baseMove t k')
    by_cases h8 : t < 8
    · rw [ite_eq_left h8, ite_eq_left h8]
    · rw [base_eq_of_seeds fun i hi => h i (by omega)]
  known k k' h := by
    have := base_eq_of_seeds fun i hi => h i (by simp only [Stage.D]; omega)
    exact ⟨by rw [this], rfl, fun _ => this⟩
  flip_flip k := by
    have : ∀ A, flipLow (flipLow A) = A := by decide +kernel
    exact Prod.ext rfl (Prod.ext (this _) rfl)
  u_flip _ := rfl
  abs_flip _ := rfl
  s_flip k := by
    have : ∀ A, h8 1 (flipLow A) = !h8 1 A := by decide +kernel
    exact this _

theorem sum_sign_eq {α : Type} [Fintype α] (f : α → Bool) :
    ∑ a, sign (f a) = 2 * ((univ.filter fun a => f a = true).card : ℝ) - Fintype.card α := by
  have h : ∀ a, sign (f a) = 2 * (if f a = true then 1 else 0) - 1 := fun a => by
    cases f a <;> norm_num [sign]
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem card_coord_two : Fintype.card (Coord 2) = 256 := by simp [Coord]

theorem base_fair : baseStage.Fair 0 := by
  refine ⟨fun t ht => ?_, fun t t' htt ht' => ?_⟩
  · change ∑ k : Coord 2, sign (baseMove t k) = 0
    rw [sum_sign_eq, base_balanced t ht, card_coord_two]; norm_num
  · change |∑ k : Coord 2, sign (baseMove t k) * sign (baseMove t' k)| ≤ _
    simp only [← sign_beq]
    rw [sum_sign_eq, base_pairs t' ht' t htt, card_coord_two]; norm_num

/-- Needed for the orthogonality of the first dates to the later carriers. -/
theorem baseMove_fresh (t : ℕ) (ht : t ≠ 7) (u : Fin 4) (A : Fin 8) (q : Bool) (z : Fin (2 * 2)) :
    baseMove t (u, A, !q, z) = baseMove t (u, A, q, z) := by
  match t, ht with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  | 7, h => exact absurd rfl h
  | _ + 8, _ => rfl

theorem base_phaseOne : PhaseOne baseStage 2 where
  good := base_good
  fair := base_fair
  abs_false _ := rfl
  coords := by
    refine ⟨fun k => k, fun _ => rfl, fun _ => rfl, ⟨1, fun f => (one_mul _).symm⟩,
      fun H hH t _ b hb j h hh => ?_⟩
    change ∑ k : Coord 2, sign (baseMove t k) * sign (carrier H b j k) * h k.1 k.2.2.2 = 0
    by_cases h7 : t = 7
    · subst h7
      have e : ∀ k : Coord 2, sign (baseMove 7 k) * sign (carrier H b j k) * h k.1 k.2.2.2 =
          sign (h8 4 k.2.1) * sign (h8 (row b j) k.2.1) * (sign (H b k.2.2.2) * h k.1 k.2.2.2) :=
        fun k => by
          simp only [baseMove, carrier, sign_beq]
          linear_combination (sign (h8 4 k.2.1) * sign (h8 (row b j) k.2.1) *
            (sign (H b k.2.2.2) * h k.1 k.2.2.2)) * sign_mul_self k.2.2.1
      simp only [e]
      by_cases hr : (4 : Fin 8) = row b j
      · have hb0 : b ≠ 0 := fun h0 => by
          rw [row, ite_eq_left h0] at hr
          have := congrArg Fin.val hr
          simp only at this
          change 4 = (j : ℕ) at this
          omega
        refine sum_coord_z _ fun u A q => ?_
        have h1 := hH.2 0 b (by omega) hb (Ne.symm hb0)
        simp only [hH.1] at h1
        calc _ = ∑ z, (sign (h8 4 A) * sign (h8 (row b j) A) * h u 0) *
              (sign true * sign (H b z)) := by
              refine sum_congr rfl fun z _ => ?_
              rw [hh hb0 u z 0]; simp only [sign, ite_true]; ring
          _ = 0 := by rw [← mul_sum, h1, mul_zero]
      · refine sum_coord_A _ fun u q z => ?_
        simp only
        rw [← sum_mul, h8_orthogonal _ _ hr, zero_mul]
    · refine sum_coord_q _ fun u A q z => ?_
      simp only [baseMove_fresh t h7, carrier, sign_beq, sign_not]; ring

end PairwiseFairSolventTradingGapSynthesis
