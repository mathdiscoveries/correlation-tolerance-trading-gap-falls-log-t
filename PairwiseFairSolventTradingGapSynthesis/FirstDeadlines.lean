/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.Mistakes
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.IntervalCases

/-! # Mistakes before the first deadlines

The deadlines `n_i = 2^(3 * 2^(i-1) - 1)` and the bound on the expected number of mistakes before the last
deadline that is at most `min(T, 1/ρ)` (Claim A of the written proof). -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

/-- The deadlines `n_0 = 0` and `n_i = 2^(3 * 2^(i-1) - 1)` for `i ≥ 1`. -/
def deadline : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 ^ (3 * 2 ^ i - 1)

theorem deadline_succ_pos (i : ℕ) : 4 ≤ deadline (i + 1) := by
  have h : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (3 * 2 ^ i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_mul_deadline_le (i : ℕ) : 2 * deadline i ≤ deadline (i + 1) := by
  cases i with
  | zero => simp [deadline]
  | succ i =>
    have h : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    calc 2 * deadline (i + 1) = 2 ^ (3 * 2 ^ i - 1 + 1) := by rw [deadline, pow_succ]; ring
      _ ≤ 2 ^ (3 * 2 ^ (i + 1) - 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)

theorem deadline_mono : Monotone deadline :=
  monotone_nat_of_le_succ fun i => le_trans (by omega) (two_mul_deadline_le i)

/-- The product formula for the deadlines in Step 3 of the written proof. -/
theorem deadline_prod (i : ℕ) :
    (∏ l ∈ range i, deadline (l + 1)) * 2 ^ (i + 2) = deadline (i + 1) := by
  induction i with
  | zero => simp [deadline]
  | succ i ih =>
    have h : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    calc (∏ l ∈ range (i + 1), deadline (l + 1)) * 2 ^ (i + 1 + 2)
        = ((∏ l ∈ range i, deadline (l + 1)) * 2 ^ (i + 2)) * (2 * deadline (i + 1)) := by
          rw [prod_range_succ]; ring
      _ = deadline (i + 1) * (2 * deadline (i + 1)) := by rw [ih]
      _ = 2 ^ (3 * 2 ^ i - 1 + (3 * 2 ^ i - 1) + 1) := by rw [deadline, pow_succ, pow_add]; ring
      _ = deadline (i + 1 + 1) := by rw [deadline]; congr 1; rw [pow_succ]; omega

/-- The bound of the product of deadlines in the proof of Claim A. -/
theorem deadline_window (d k : ℕ) :
    (∏ j ∈ range k, deadline (j + (d + 1))) * (2 ^ (d + k + 2) * 4 ^ d) ≤ deadline (d + k + 1) := by
  rw [← deadline_prod (d + k), prod_range_add]
  have h : 4 ^ d ≤ ∏ l ∈ range d, deadline (l + 1) := by
    rw [← card_range d, ← prod_const, card_range]
    exact prod_le_prod₀ (fun _ _ => by norm_num) fun l _ => deadline_succ_pos l
  have h2 : ∏ x ∈ range k, deadline (d + x + 1) = ∏ j ∈ range k, deadline (j + (d + 1)) :=
    prod_congr rfl fun j _ => by congr 1; omega
  rw [h2]
  calc _ = 4 ^ d * ((∏ j ∈ range k, deadline (j + (d + 1))) * 2 ^ (d + k + 2)) := by ring
    _ ≤ (∏ l ∈ range d, deadline (l + 1)) *
        ((∏ j ∈ range k, deadline (j + (d + 1))) * 2 ^ (d + k + 2)) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

variable {Ω : Type} [Fintype Ω]

/-- The deficit `i - M` reaches `d` for the first time at the deadline `i`. -/
def FirstDeficit (w : Ω → ℝ) (x : ℕ → Ω → Bool) (d i : ℕ) (ω : Ω) : Prop :=
  (missSet w x (deadline i) ω).card + d ≤ i ∧ ∀ l < i, l < (missSet w x (deadline l) ω).card + d

/-- The count of the compatible prefixes in the proof of Claim A. -/
theorem exists_tuple (s : Finset ℕ) (k : ℕ) (hk : s.card = k) (N : ℕ → ℕ)
    (h : ∀ j < k, j < (s.filter (· < N j)).card) :
    ∃ f ∈ Fintype.piFinset fun j : Fin k => range (N j), univ.image f = s := by
  classical
  refine ⟨fun j => s.orderEmbOfFin hk j, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro j
    rw [mem_range]
    by_contra hj
    rw [not_lt] at hj
    have hsub : s.filter (· < N j) ⊆ (Iio j).image fun i => s.orderEmbOfFin hk i := by
      intro e he
      rw [mem_filter] at he
      have : e ∈ Set.range (s.orderEmbOfFin hk) := by rw [range_orderEmbOfFin]; exact he.1
      obtain ⟨i, rfl⟩ := this
      rw [mem_image]
      refine ⟨i, ?_, rfl⟩
      rw [mem_Iio, ← (s.orderEmbOfFin hk).lt_iff_lt]
      exact he.2.trans_le hj
    have h1 := (card_le_card hsub).trans card_image_le
    rw [Fin.card_Iio] at h1
    exact absurd (h j j.2) (not_lt.2 h1)
  · ext e
    rw [mem_image]
    constructor
    · rintro ⟨j, -, rfl⟩; exact orderEmbOfFin_mem s hk j
    · intro he
      have : e ∈ Set.range (s.orderEmbOfFin hk) := by rw [range_orderEmbOfFin]; exact he
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, mem_univ _, rfl⟩

theorem missSet_filter_lt (w : Ω → ℝ) (x : ℕ → Ω → Bool) {m n : ℕ} (h : m ≤ n) (ω : Ω) :
    (missSet w x n ω).filter (· < m) = missSet w x m ω := by
  ext i
  rw [mem_filter, mem_missSet, mem_missSet]
  exact ⟨fun h' => ⟨h'.2, h'.1.2⟩, fun h' => ⟨⟨h'.1.trans_le h, h'.2⟩, h'.1⟩⟩

/-- The union bound in the proof of Claim A. -/
theorem pr_firstDeficit_le {T : ℕ} {ρ : ℝ} {w : Ω → ℝ} {x : ℕ → Ω → Bool} (H : Weighted T ρ w x)
    (d k : ℕ) (hT : deadline (d + k + 1) ≤ T) (hρ : (deadline (d + k + 1) : ℝ) * ρ ≤ 1) :
    pr w (FirstDeficit w x (d + 1) (d + k + 1)) ≤ 3 / 2 * (1 / 2) ^ (d + k + 1) * (1 / 4) ^ d := by
  classical
  set i := d + k + 1 with hi
  set n := deadline i with hn
  have hdbl : 2 * deadline (d + k) ≤ n := two_mul_deadline_le _
  have hn4 : 4 ≤ n := deadline_succ_pos _
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : pr w (FirstDeficit w x (d + 1) i) ≤
      ∑ f ∈ Fintype.piFinset fun j : Fin k => range (deadline (j + (d + 1))),
        pr w fun ω => missSet w x n ω = univ.image f := by
    refine pr_le_sum H.nonneg _ fun ω hω => ?_
    obtain ⟨h2, h3⟩ := hω
    have h4 := h3 (d + k) (by omega)
    change (missSet w x n ω).card + (d + 1) ≤ i at h2
    have h5 : _ ≤ (missSet w x n ω).card := card_le_card (missSet_mono w x (deadline_mono (by omega : d + k ≤ i)) ω)
    have hk : (missSet w x n ω).card = k := by omega
    obtain ⟨f, hf, hfs⟩ := exists_tuple (missSet w x n ω) k hk (fun j => deadline (j + (d + 1)))
      fun j hj => by
        rw [missSet_filter_lt w x (deadline_mono (by omega)) ω]
        have := h3 (j + (d + 1)) (by omega)
        omega
    exact ⟨f, hf, hfs.symm⟩
  have h2 : ∀ f ∈ Fintype.piFinset fun j : Fin k => range (deadline (j + (d + 1))),
      pr w (fun ω => missSet w x n ω = univ.image f) ≤ 3 / n := fun f _ => by
    have hc : (Ico (deadline (d + k)) n).card = n - deadline (d + k) := Nat.card_Ico _ _
    have h := pr_le_of_constant H (Ico (deadline (d + k)) n)
      (fun t ht => (mem_Ico.1 ht).2.trans_le hT) (by rw [hc]; omega)
      (fun ω => missSet w x n ω = univ.image f) fun ω ω' h h' t ht =>
        bits_eq_of_missSet_eq (h.trans h'.symm) t (mem_Ico.1 ht).2
    rw [hc] at h
    have hge : (n : ℝ) / 2 ≤ ((n - deadline (d + k) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 : ℝ) * deadline (d + k) ≤ n := by exact_mod_cast hdbl
      linarith
    have h6 : 1 / ((n - deadline (d + k) : ℕ) : ℝ) ≤ 2 / n := by
      calc 1 / ((n - deadline (d + k) : ℕ) : ℝ) ≤ 1 / ((n : ℝ) / 2) :=
            one_div_le_one_div_of_le (by positivity) hge
        _ = 2 / n := by rw [one_div_div]
    have h7 : ρ ≤ 1 / n := by rw [le_div_iff₀ hnR]; linarith
    calc _ ≤ _ := h
      _ ≤ 2 / n + 1 / n := add_le_add h6 h7
      _ = 3 / n := by ring
  have h3 := h1.trans (sum_le_sum h2)
  rw [sum_const, Fintype.card_piFinset, nsmul_eq_mul] at h3
  simp only [card_range] at h3
  rw [Fin.prod_univ_eq_prod_range (fun j => deadline (j + (d + 1))) k] at h3
  have h4 : ((∏ j ∈ range k, deadline (j + (d + 1)) : ℕ) : ℝ) * (2 ^ (d + k + 2) * 4 ^ d) ≤ n := by
    exact_mod_cast deadline_window d k
  refine h3.trans ?_
  rw [mul_div_assoc', div_le_iff₀ hnR]
  have h5 : (3 / 2 * (1 / 2 : ℝ) ^ (d + k + 1) * (1 / 4) ^ d) * (2 ^ (d + k + 2) * 4 ^ d) = 3 := by
    have a1 : (1 / 2 : ℝ) ^ (d + k + 1) * 2 ^ (d + k + 1) = 1 := by rw [← mul_pow]; norm_num
    have a2 : (1 / 4 : ℝ) ^ d * 4 ^ d = 1 := by rw [← mul_pow]; norm_num
    calc _ = 3 * ((1 / 2 : ℝ) ^ (d + k + 1) * 2 ^ (d + k + 1)) * ((1 / 4 : ℝ) ^ d * 4 ^ d) := by
          rw [pow_succ (2 : ℝ) (d + k + 1)]; ring
      _ = 3 := by rw [a1, a2]; norm_num
  have hpos : (0 : ℝ) < 2 ^ (d + k + 2) * 4 ^ d := by positivity
  have hp : (0 : ℝ) ≤ 3 / 2 * (1 / 2 : ℝ) ^ (d + k + 1) * (1 / 4) ^ d := by positivity
  have h6 := mul_le_mul_of_nonneg_left h4 hp
  calc _ = (3 / 2 * (1 / 2 : ℝ) ^ (d + k + 1) * (1 / 4) ^ d) *
        (((∏ j ∈ range k, deadline (j + (d + 1)) : ℕ) : ℝ) * (2 ^ (d + k + 2) * 4 ^ d)) := by
        rw [show ∀ p : ℝ, (3 / 2 * (1 / 2 : ℝ) ^ (d + k + 1) * (1 / 4) ^ d) *
          (p * (2 ^ (d + k + 2) * 4 ^ d)) = p * ((3 / 2 * (1 / 2 : ℝ) ^ (d + k + 1) * (1 / 4) ^ d) *
          (2 ^ (d + k + 2) * 4 ^ d)) from fun p => by ring, h5]
    _ ≤ _ := h6

/-- The sum over the first indices in the proof of Claim A. -/
theorem pr_deficit_le {T : ℕ} {ρ : ℝ} {w : Ω → ℝ} {x : ℕ → Ω → Bool} (H : Weighted T ρ w x)
    (a d : ℕ) (hT : deadline a ≤ T) (hρ : (deadline a : ℝ) * ρ ≤ 1) :
    pr w (fun ω => (missSet w x (deadline a) ω).card + (d + 1) ≤ a) ≤ 3 / 2 * (1 / 8) ^ d := by
  classical
  have h1 : pr w (fun ω => (missSet w x (deadline a) ω).card + (d + 1) ≤ a) ≤
      ∑ k ∈ range (a - d), pr w (FirstDeficit w x (d + 1) (d + k + 1)) := by
    refine pr_le_sum H.nonneg _ fun ω hω => ?_
    have hex : ∃ i, (missSet w x (deadline i) ω).card + (d + 1) ≤ i := ⟨a, hω⟩
    have hs := Nat.find_spec hex
    have hle : Nat.find hex ≤ a := Nat.find_le hω
    refine ⟨Nat.find hex - (d + 1), by rw [mem_range]; omega, ?_⟩
    rw [show d + (Nat.find hex - (d + 1)) + 1 = Nat.find hex by omega]
    exact ⟨hs, fun l hl => not_le.1 (Nat.find_min hex hl)⟩
  have h2 : ∀ k ∈ range (a - d), pr w (FirstDeficit w x (d + 1) (d + k + 1)) ≤
      3 / 4 * (1 / 8) ^ d * (1 / 2) ^ k := fun k hk => by
    rw [mem_range] at hk
    have hle : deadline (d + k + 1) ≤ deadline a := deadline_mono (by omega)
    have := pr_firstDeficit_le H d k (hle.trans hT) (le_trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hle) H.rho_nonneg) hρ)
    refine this.trans (le_of_eq ?_)
    rw [pow_succ, pow_add, show (1 / 8 : ℝ) = 1 / 2 * (1 / 4) by norm_num, mul_pow]; ring
  refine h1.trans ((sum_le_sum h2).trans ?_)
  rw [← mul_sum]
  have h3 : ∑ k ∈ range (a - d), (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) < (1 / 2) ^ (a - d) := by positivity
    have e : ((1 / 2 : ℝ) ^ (a - d) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2) ^ (a - d)) := by ring
    linarith
  have : (0 : ℝ) ≤ 3 / 4 * (1 / 8) ^ d := by positivity
  nlinarith

/-- **Claim A** of the written proof. -/
theorem expected_mistakes_first {T : ℕ} {ρ : ℝ} {w : Ω → ℝ} {x : ℕ → Ω → Bool}
    (H : Weighted T ρ w x) (a : ℕ) (hT : deadline a ≤ T) (hρ : (deadline a : ℝ) * ρ ≤ 1) :
    (a : ℝ) - 12 / 7 ≤ ∑ ω, w ω * (min (missSet w x (deadline a) ω).card a : ℕ) := by
  classical
  have h1 : ∀ ω, (a : ℝ) - (min (missSet w x (deadline a) ω).card a : ℕ) =
      ∑ d ∈ range a, if (missSet w x (deadline a) ω).card + (d + 1) ≤ a then (1 : ℝ) else 0 := fun ω => by
    rw [sum_boole]
    have : ((range a).filter fun d => (missSet w x (deadline a) ω).card + (d + 1) ≤ a) =
        range (a - min (missSet w x (deadline a) ω).card a) := by
      ext d; rw [mem_filter, mem_range, mem_range]; omega
    rw [this, card_range, Nat.cast_sub (min_le_right _ _)]
  have h2 : (a : ℝ) - ∑ ω, w ω * (min (missSet w x (deadline a) ω).card a : ℕ) =
      ∑ d ∈ range a, pr w (fun ω => (missSet w x (deadline a) ω).card + (d + 1) ≤ a) := by
    calc (a : ℝ) - ∑ ω, w ω * (min (missSet w x (deadline a) ω).card a : ℕ)
        = ∑ ω, w ω * ((a : ℝ) - (min (missSet w x (deadline a) ω).card a : ℕ)) := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, H.sum_one, one_mul]
      _ = _ := by
          simp only [h1, mul_sum, pr]
          rw [sum_comm]
          exact sum_congr rfl fun d _ => sum_congr rfl fun ω _ => by split_ifs <;> simp
  have h3 : ∑ d ∈ range a, pr w (fun ω => (missSet w x (deadline a) ω).card + (d + 1) ≤ a) ≤ 12 / 7 := by
    refine (sum_le_sum fun d _ => pr_deficit_le H a d hT hρ).trans ?_
    rw [← mul_sum, geom_sum_eq (by norm_num)]
    have : (0 : ℝ) < (1 / 8) ^ a := by positivity
    have e : ((1 / 8 : ℝ) ^ a - 1) / (1 / 8 - 1) = 8 / 7 * (1 - (1 / 8) ^ a) := by ring
    linarith
  linarith

end PairwiseFairSolventTradingGapSynthesis
