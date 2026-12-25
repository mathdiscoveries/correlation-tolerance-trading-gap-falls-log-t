/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.Limit
public import PairwiseFairSolventTradingGapSynthesis.Parameters
public import PairwiseFairSolventTradingGapSynthesis.LowerBound

/-! # The count of the mistakes

The sequence of stages of the whole construction, and the number of epochs that have started by the date `T`
(Step 12 of the written proof). -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

theorem exists_chain {ρ : ℝ} (K : ℕ → ℕ) (Inv : ℕ → Stage → Prop) (h0 : Inv 0 baseStage)
    (hgood : ∀ n S, Inv n S → S.Good ∧ S.Fair ρ)
    (step : ∀ n S, Inv n S → ∃ E : Epoch S, E.K = K n ∧ Inv (n + 1) (S.next E)) :
    ∃ C : Chain ρ, C.K = K ∧ ∀ n, Inv n (C.S n) := by
  choose E hE hI using step
  let q : (n : ℕ) → {S : Stage // Inv n S} := fun n =>
    Nat.rec ⟨baseStage, h0⟩ (fun n s => ⟨s.1.next (E n s.1 s.2), hI n s.1 s.2⟩) n
  exact ⟨⟨fun n => (q n).1, K, fun n => hE n _ (q n).2 ▸ (E n _ (q n).2).hK, fun n => (hgood n _ (q n).2).1,
    fun n => (hgood n _ (q n).2).2, rfl, fun n =>
      hE n _ (q n).2 ▸ (q n).1.extends_next (E n _ (q n).2)⟩, rfl, fun n => (q n).2⟩

theorem logLog_nonneg (x : ℝ) : 0 ≤ logLog x := by
  refine Real.logb_nonneg one_lt_two ?_
  rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
  simp

theorem logLog_mono {x y : ℝ} (h : x ≤ y) : logLog x ≤ logLog y := by
  have h2 : (0 : ℝ) < max x 2 := by positivity
  refine Real.logb_le_logb_of_le one_lt_two (Real.logb_pos one_lt_two ?_)
    (Real.logb_le_logb_of_le one_lt_two h2 (max_le_max_right 2 h))
  linarith [le_max_right x 2]

theorem le_logLog {k : ℕ} {x : ℝ} (h : (2 : ℝ) ^ 2 ^ k ≤ x) : (k : ℝ) ≤ logLog x := by
  have h1 : ((2 : ℝ) ^ k) ≤ Real.logb 2 (max x 2) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    refine le_trans (le_of_eq ?_) (h.trans (le_max_left x 2))
    rw [← Real.rpow_natCast 2 (2 ^ k)]; push_cast; rfl
  rw [logLog, Real.le_logb_iff_rpow_le one_lt_two (lt_of_lt_of_le (by positivity) h1), Real.rpow_natCast]
  exact h1

theorem card_le_of_forall_le {A : Finset ℕ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ k ∈ A, (k : ℝ) ≤ x) :
    (A.card : ℝ) ≤ x + 1 := by
  have h1 : A ⊆ range (⌊x⌋₊ + 1) := fun k hk => mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (h k hk)))
  have h2 := card_le_card h1
  rw [card_range] at h2
  calc (A.card : ℝ) ≤ ⌊x⌋₊ + 1 := by exact_mod_cast h2
    _ ≤ x + 1 := by linarith [Nat.floor_le hx]

namespace Chain

variable {ρ : ℝ} (C : Chain ρ)

theorem alive_le_one (n : ℕ) : C.alive n ≤ 1 := by
  have h : (0 : ℝ) < Fintype.card (C.S n).Ω := by exact_mod_cast Fintype.card_pos
  rw [alive, div_le_one h]
  calc _ ≤ ∑ _ω : (C.S n).Ω, (1 : ℝ) := sum_le_sum fun ω _ => by split_ifs <;> norm_num
    _ = _ := by simp

theorem K_lt {n T : ℕ} (h : (C.S (n + 1)).D < T) : C.K n < T := by
  rw [C.D_succ] at h; have := C.K_pos n; omega

/-- The epochs that have started by the date `T`. -/
def started (T : ℕ) : Finset ℕ := (range T).filter fun k => (C.S k).D < T

theorem sum_alive_eq (T : ℕ) :
    ∑ k ∈ range T, (if (C.S k).D < T then C.alive k else 0) = ∑ k ∈ C.started T, C.alive k := by
  rw [started, sum_filter]

theorem first_index_le {k T : ℕ} (hK : ∀ n < k, C.K n = 2 * 2 ^ 2 ^ n) (h : (C.S k).D < T) :
    (k : ℝ) ≤ logLog T + 1 := by
  cases k with
  | zero => have := logLog_nonneg T; push_cast; linarith
  | succ n =>
    have h1 := C.K_lt h
    rw [hK n (by omega)] at h1
    have h2 : (2 : ℝ) ^ 2 ^ n ≤ T := by
      have : 2 ^ 2 ^ n ≤ T := by omega
      exact_mod_cast this
    push_cast
    linarith [le_logLog h2]

end Chain

theorem logStar_tower_ge {i : ℕ} {x : ℝ} (hx : x ≤ 2 ^ 2 ^ i) : ∀ j,
    logStar x + j ≤ logStar ((tower i j : ℕ) : ℝ)
  | 0 => by
    refine logStar_mono (hx.trans ?_)
    have : 2 ^ 2 ^ i ≤ tower i 0 :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast this
  | j + 1 => by
    have h1 := logStar_tower_ge hx j
    have h2 : (0 : ℝ) < tower i j := by
      have : 0 < tower i j := by cases j <;> simp only [tower] <;> positivity
      exact_mod_cast this
    have h3 : ((tower i (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((tower i j : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; simp only [tower]; push_cast; rfl
    rw [h3, logStar_two_rpow h2]
    omega

/-- The length `i + 2` of the first phase and inequality (6) of the written proof. -/
theorem exists_phase_length {ρ : ℝ} (h0 : 0 < ρ) :
    ∃ i : ℕ, 1 ≤ i ∧ 1 ≤ ρ * 2 ^ 2 ^ i ∧ (i : ℝ) ≤ logLog (1 / ρ) + 1 := by
  classical
  have hex : ∃ i, 1 ≤ ρ * 2 ^ 2 ^ (i + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (1 / ρ)
    refine ⟨n, ?_⟩
    rw [div_le_iff₀ h0] at hn
    have h1 : n ≤ 2 ^ 2 ^ (n + 1) := by
      have h2 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ (n + 1) < 2 ^ 2 ^ (n + 1) := Nat.lt_two_pow_self
      omega
    have h2 : (n : ℝ) ≤ 2 ^ 2 ^ (n + 1) := by exact_mod_cast h1
    nlinarith
  refine ⟨Nat.find hex + 1, by omega, Nat.find_spec hex, ?_⟩
  push_cast
  rcases h : Nat.find hex with _ | b
  · have := logLog_nonneg (1 / ρ); push_cast; linarith
  · have h1 := Nat.find_min hex (by omega : b < Nat.find hex)
    have h2 : (2 : ℝ) ^ 2 ^ (b + 1) ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
    linarith [le_logLog h2]

theorem sum_halves (n : ℕ) : ∑ j ∈ range n, ((1 : ℝ) / 2) ^ (j + 1) ≤ 1 := by
  have h : ∀ n, ∑ j ∈ range n, ((1 : ℝ) / 2) ^ (j + 1) = 1 - (1 / 2) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  linarith

/-- **Step 12** of the written proof. -/
theorem exists_good_chain {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : ∃ C : Chain ρ, ∀ T : ℕ,
    ((C.started T).card : ℝ) ≤ logLog (pairHorizon T ρ) + starExcess T ρ + 4 ∧
    ∑ k ∈ C.started T, C.alive k ≤ rate T ρ + 41 / 8 := by
  rcases eq_or_lt_of_le hρ.1 with h0 | h0
  · subst h0
    obtain ⟨C, hK, -⟩ := exists_chain (ρ := 0) (fun n => 2 * 2 ^ 2 ^ n) First first_base
      (fun n S P => ⟨P.one.good, P.one.fair⟩) fun n S P => P.step
    refine ⟨C, fun T => ?_⟩
    have h1 : ((C.started T).card : ℝ) ≤ logLog T + 1 + 1 :=
      card_le_of_forall_le (by linarith [logLog_nonneg T]) fun k hk =>
        C.first_index_le (fun n _ => by rw [hK]) (mem_filter.1 hk).2
    have h2 : ∑ k ∈ C.started T, C.alive k ≤ (C.started T).card := by
      calc _ ≤ ∑ _k ∈ C.started T, (1 : ℝ) := sum_le_sum fun k _ => C.alive_le_one k
        _ = _ := by simp
    simp only [rate, pairHorizon, starExcess, ite_true]
    constructor <;> linarith
  · obtain ⟨i, hi, hρi, hil⟩ := exists_phase_length h0
    obtain ⟨C, hK, hC⟩ := exists_chain (ρ := ρ)
      (fun n => if n < i + 2 then 2 * 2 ^ 2 ^ n else tower i (n - (i + 2) + 1))
      (fun n S => if n < i + 2 then First n S else Second ρ i (n - (i + 2)) S)
      (by rw [ite_eq_left (by omega)]; exact first_base)
      (fun n S P => by
        split_ifs at P
        · refine ⟨P.one.good, P.one.fair.1, fun t t' h h' => (P.one.fair.2 t t' h h').trans ?_⟩
          rw [zero_mul]; positivity
        · obtain ⟨m, P, -⟩ := P
          exact ⟨P.good, P.fair⟩)
      (fun n S P => by
        by_cases hn : n < i + 2
        · simp only [hn, ite_true] at P ⊢
          obtain ⟨E, hE, hE'⟩ := P.step
          refine ⟨E, hE, ?_⟩
          by_cases hn' : n + 1 < i + 2
          · rw [ite_eq_left hn']; exact hE'
          · rw [ite_eq_right hn']
            obtain rfl : n = i + 1 := by omega
            rw [show i + 1 + 1 - (i + 2) = 0 by omega]
            exact hE'.toSecond h0 hρ.2 hi hρi
        · simp only [hn, ite_false] at P ⊢
          obtain ⟨E, hE, hE'⟩ := P.step h0 hρ.2 hi hρi
          refine ⟨E, hE, ?_⟩
          rw [ite_eq_right (by omega), show n + 1 - (i + 2) = n - (i + 2) + 1 by omega]
          exact hE')
    refine ⟨C, fun T => ?_⟩
    have hK1 : ∀ n < i + 2, C.K n = 2 * 2 ^ 2 ^ n := fun n hn => by
      rw [hK]; simp only [hn, ite_true]
    have hK2 : ∀ j, C.K (i + 2 + j) = tower i (j + 1) := fun j => by
      rw [hK]; simp only [show ¬ i + 2 + j < i + 2 by omega, ite_false, Nat.add_sub_cancel_left]
    have hal : ∀ j, C.alive (i + 2 + j) ≤ 1 - ρ + 9 / 8 * (1 / 2) ^ j := fun j => by
      have h1 := hC (i + 2 + j)
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at h1
      obtain ⟨m, P, -, -, -, h2⟩ := h1
      have h3 := sum_unabsorbed_shift P.good P.count fun _ => 1
      have h4 : (0 : ℝ) < Fintype.card (C.S (i + 2 + j)).Ω := by exact_mod_cast Fintype.card_pos
      rw [Chain.alive, div_le_iff₀ h4, h3]
      refine le_trans (le_of_eq ?_) h2
      simp; ring
    have hΔ : starExcess T ρ = max 0 ((logStar T : ℝ) - logStar (1 / ρ)) := by
      rw [starExcess, ite_eq_right h0.ne']
    have hΔ0 : 0 ≤ starExcess T ρ := by rw [hΔ]; exact le_max_left _ _
    have hph : pairHorizon T ρ = min (T : ℝ) (1 / ρ) := by rw [pairHorizon, ite_eq_right h0.ne']
    set A := C.started T with hA
    set A1 := A.filter fun k => k < i + 2 with hA1
    set A2 := A.filter fun k => ¬ k < i + 2 with hA2
    -- the first phase
    have h1 : (A1.card : ℝ) ≤ logLog (pairHorizon T ρ) + 3 := by
      have e1 : (A1.card : ℝ) ≤ logLog T + 1 + 1 :=
        card_le_of_forall_le (by linarith [logLog_nonneg T]) fun k hk => by
          obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
          exact C.first_index_le (fun n hn => hK1 n (hn.trans hk2)) (mem_filter.1 hk1).2
      have e2 : (A1.card : ℝ) ≤ i + 2 := by
        have : A1 ⊆ range (i + 2) := fun k hk => mem_range.2 (mem_filter.1 hk).2
        have := card_le_card this
        rw [card_range] at this
        exact_mod_cast this
      rw [hph]
      rcases min_choice (T : ℝ) (1 / ρ) with h | h <;> rw [h] <;> linarith
    -- the second phase
    have h2 : A2 ⊆ (range (⌊starExcess T ρ⌋₊ + 1)).image fun j => i + 2 + j := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
      have hD := (mem_filter.1 hk1).2
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk2)
      refine mem_image.2 ⟨j, mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), rfl⟩
      cases j with
      | zero => simpa using hΔ0
      | succ j =>
        have e1 : tower i (j + 1) < T := by
          rw [← hK2 j]
          exact C.K_lt hD
        have e2 : (1 / ρ) ≤ 2 ^ 2 ^ i := by rw [div_le_iff₀ h0]; linarith
        have e3 := logStar_tower_ge e2 (j + 1)
        have e4 : logStar (tower i (j + 1) : ℝ) ≤ logStar (T : ℝ) :=
          logStar_mono (by exact_mod_cast e1.le)
        have e5 : (logStar (1 / ρ) : ℝ) + ((j + 1 : ℕ) : ℝ) ≤ logStar (T : ℝ) := by
          exact_mod_cast e3.trans e4
        rw [hΔ]
        exact le_max_of_le_right (by linarith)
    have hfl : (⌊starExcess T ρ⌋₊ : ℝ) ≤ starExcess T ρ := Nat.floor_le hΔ0
    have h3 : (A2.card : ℝ) ≤ starExcess T ρ + 1 := by
      have := (card_le_card h2).trans card_image_le
      rw [card_range] at this
      calc (A2.card : ℝ) ≤ ⌊starExcess T ρ⌋₊ + 1 := by exact_mod_cast this
        _ ≤ _ := by linarith
    have h4 : A.card = A1.card + A2.card := (card_filter_add_card_filter_not _).symm
    have h5 : ∑ k ∈ A2, C.alive k ≤ (1 - ρ) * starExcess T ρ + 17 / 8 := by
      have hnn : ∀ k, 0 ≤ C.alive k := fun k =>
        div_nonneg (sum_nonneg fun ω _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
      calc ∑ k ∈ A2, C.alive k
          ≤ ∑ k ∈ (range (⌊starExcess T ρ⌋₊ + 1)).image fun j => i + 2 + j, C.alive k :=
            sum_le_sum_of_subset_of_nonneg h2 fun k _ _ => hnn k
        _ = ∑ j ∈ range (⌊starExcess T ρ⌋₊ + 1), C.alive (i + 2 + j) :=
            sum_image fun x _ y _ h => by simpa using h
        _ = ∑ j ∈ range ⌊starExcess T ρ⌋₊, C.alive (i + 2 + (j + 1)) + C.alive (i + 2 + 0) :=
            sum_range_succ' _ _
        _ ≤ ∑ j ∈ range ⌊starExcess T ρ⌋₊, (1 - ρ + 9 / 8 * (1 / 2) ^ (j + 1)) + 1 :=
            add_le_add (sum_le_sum fun j _ => hal (j + 1)) (C.alive_le_one _)
        _ = ⌊starExcess T ρ⌋₊ * (1 - ρ) +
              9 / 8 * ∑ j ∈ range ⌊starExcess T ρ⌋₊, ((1 : ℝ) / 2) ^ (j + 1) + 1 := by
            rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := by
            have e1 := sum_halves ⌊starExcess T ρ⌋₊
            have e2 := mul_le_mul_of_nonneg_right hfl (sub_nonneg.2 hρ.2)
            linarith
    have h6 : ∑ k ∈ A1, C.alive k ≤ A1.card := by
      calc _ ≤ ∑ _k ∈ A1, (1 : ℝ) := sum_le_sum fun k _ => C.alive_le_one k
        _ = _ := by simp
    refine ⟨by rw [h4]; push_cast; linarith, ?_⟩
    rw [← sum_filter_add_sum_filter_not A (fun k => k < i + 2), rate]
    linarith

end PairwiseFairSolventTradingGapSynthesis
