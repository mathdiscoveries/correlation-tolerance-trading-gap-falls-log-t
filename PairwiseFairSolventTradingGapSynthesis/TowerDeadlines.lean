/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.FirstDeadlines

/-! # Mistakes in the tower windows

The deadlines `m_i = 2^(L_i)` with `L_(i+1) = 2^(2 L_i^2 + 1)`, the probability of a window without a mistake
after few mistakes, and the resulting bound on the expected number of mistakes (Claims B and C of the written
proof). -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

/-- The exponents `L_0 = 3 * 2^a` and `L_(i+1) = 2^(2 L_i^2 + 1)`. -/
def towerExp (a : ℕ) : ℕ → ℕ
  | 0 => 3 * 2 ^ a
  | i + 1 => 2 ^ (2 * towerExp a i ^ 2 + 1)

theorem sq_lt_two_pow (n : ℕ) : 2 * n ^ 2 + 1 < 2 ^ (2 * n ^ 2 + 1) := Nat.lt_two_pow_self

theorem towerExp_ge (a i : ℕ) : a + 1 + i ≤ towerExp a i := by
  induction i with
  | zero =>
    have : a < 2 ^ a := Nat.lt_two_pow_self
    simp only [towerExp]; omega
  | succ i ih =>
    have h1 := sq_lt_two_pow (towerExp a i)
    have h2 : towerExp a i ≤ towerExp a i ^ 2 := Nat.le_self_pow (by norm_num) _
    simp only [towerExp]; omega

theorem towerExp_lt (a i : ℕ) : towerExp a i < towerExp a (i + 1) := by
  have h1 := sq_lt_two_pow (towerExp a i)
  have h2 : towerExp a i ≤ towerExp a i ^ 2 := Nat.le_self_pow (by norm_num) _
  simp only [towerExp]; omega

theorem towerExp_one_ge (a i : ℕ) : i + 10 ≤ 2 ^ (2 * towerExp a i ^ 2) := by
  have h0 := towerExp_ge a i
  induction i with
  | zero =>
    have h3 : 3 ≤ towerExp a 0 := by
      have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      simp only [towerExp]; omega
    calc 0 + 10 ≤ 2 ^ (2 * 3 ^ 2) := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by gcongr)
  | succ i ih =>
    have ih := ih (towerExp_ge a i)
    have h1 : 2 ^ (2 * towerExp a i ^ 2) < 2 ^ (2 * towerExp a (i + 1) ^ 2) :=
      Nat.pow_lt_pow_right (by norm_num) (by have := towerExp_lt a i; gcongr)
    omega

/-- The subsets of `{0, …, n - 1}` with at most `h` elements. -/
def smallSets (n h : ℕ) : Finset (Finset ℕ) := (range n).powerset.filter fun s => s.card ≤ h

theorem card_smallSets_le (n h : ℕ) : (smallSets n h).card ≤ (n + 1) ^ h := by
  induction h with
  | zero =>
    rw [pow_zero, card_le_one]
    intro s hs t ht
    simp only [smallSets, mem_filter, Nat.le_zero, card_eq_zero] at hs ht
    rw [hs.2, ht.2]
  | succ h ih =>
    have hsub : smallSets n (h + 1) ⊆ (smallSets n h ×ˢ range (n + 1)).image fun q =>
        if q.2 = n then q.1 else insert q.2 q.1 := by
      intro s hs
      simp only [smallSets, mem_filter, mem_powerset] at hs
      rw [mem_image]
      rcases s.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · exact ⟨(∅, n), by simp [smallSets], by simp⟩
      · have hen := mem_range.1 (hs.1 he)
        refine ⟨(s.erase e, e), ?_, ?_⟩
        · simp only [smallSets, mem_product, mem_filter, mem_powerset, mem_range]
          refine ⟨⟨(erase_subset _ _).trans hs.1, ?_⟩, by omega⟩
          rw [card_erase_of_mem he]; omega
        · simp only [ite_eq_right hen.ne, insert_erase he]
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, card_range, pow_succ]
    exact Nat.mul_le_mul_right _ ih

variable {Ω : Type} [Fintype Ω]

/-- The event `A_(i+1)` of the written proof: at most `L_i` mistakes before `m_i` and none in the window from
`m_i` to `m_(i+1)`. -/
def QuietWindow (w : Ω → ℝ) (x : ℕ → Ω → Bool) (a i : ℕ) (ω : Ω) : Prop :=
  (missSet w x (2 ^ towerExp a i) ω).card ≤ towerExp a i ∧
    missSet w x (2 ^ towerExp a (i + 1)) ω = missSet w x (2 ^ towerExp a i) ω

/-- **Claim B** of the written proof. -/
theorem pr_quietWindow_le {T : ℕ} {ρ : ℝ} {w : Ω → ℝ} {x : ℕ → Ω → Bool} (H : Weighted T ρ w x)
    (a i : ℕ) (hT : 2 ^ towerExp a (i + 1) ≤ T) :
    pr w (QuietWindow w x a i) ≤ ρ + 2 * (1 / 2) ^ (i + 10) := by
  classical
  set L := towerExp a i with hL
  set R := 2 ^ (2 * L ^ 2) with hR
  have hL' : towerExp a (i + 1) = 2 * R := by simp only [towerExp]; rw [pow_succ, ← hL]; ring
  have hL1 : 1 ≤ L := by have := towerExp_ge a i; omega
  have hlt : L < 2 * R := by rw [← hL']; exact towerExp_lt a i
  have hdbl : 2 * 2 ^ L ≤ 2 ^ (2 * R) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
  have hc : (Ico (2 ^ L) (2 ^ (2 * R))).card = 2 ^ (2 * R) - 2 ^ L := Nat.card_Ico _ _
  have hpos : 0 < 2 ^ L := by positivity
  have h1 := pr_le_of_pieces H (Ico (2 ^ L) (2 ^ (2 * R)))
    (fun t ht => (mem_Ico.1 ht).2.trans_le (by rwa [hL'] at hT)) (by rw [hc]; omega)
    (QuietWindow w x a i) (smallSets (2 ^ L) L) (fun ω => missSet w x (2 ^ L) ω)
    (fun ω hω => by
      simp only [smallSets, mem_filter, mem_powerset]
      exact ⟨fun j hj => mem_range.2 (mem_missSet.1 hj).1, hω.1⟩)
    fun ω ω' hω hω' hk t ht => by
      refine bits_eq_of_missSet_eq (w := w) (n := 2 ^ (2 * R)) ?_ t (mem_Ico.1 ht).2
      have e1 := hω.2
      have e2 := hω'.2
      rw [hL'] at e1 e2
      rw [e1, e2]; exact hk
  have hF : (smallSets (2 ^ L) L).card ≤ R := by
    refine (card_smallSets_le _ _).trans ?_
    have h2 : 2 ^ L + 1 ≤ 2 ^ (2 * L) := by
      have h3 : 2 ≤ 2 ^ L := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL1
      rw [two_mul, pow_add]; nlinarith
    calc (2 ^ L + 1) ^ L ≤ (2 ^ (2 * L)) ^ L := Nat.pow_le_pow_left h2 _
      _ = R := by rw [hR, ← pow_mul]; congr 1; ring
  rw [hc] at h1
  have hge : (2 : ℝ) ^ (2 * R) / 2 ≤ ((2 ^ (2 * R) - 2 ^ L : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 : ℝ) * 2 ^ L ≤ 2 ^ (2 * R) := by exact_mod_cast hdbl
    push_cast; linarith
  have h2 : (2 : ℝ) ^ (smallSets (2 ^ L) L).card / ((2 ^ (2 * R) - 2 ^ L : ℕ) : ℝ) ≤
      2 * (1 / 2) ^ R := by
    calc _ ≤ (2 : ℝ) ^ R / (2 ^ (2 * R) / 2) :=
          div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hF) (by positivity) hge
      _ = 2 * (1 / 2) ^ R := by
          rw [two_mul, pow_add, one_div, inv_pow]; field_simp
  have h3 : (1 / 2 : ℝ) ^ R ≤ (1 / 2) ^ (i + 10) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (towerExp_one_ge a i)
  linarith

open Classical in
/-- **Claim C** of the written proof, by induction on the number of windows. -/
theorem mistakes_ge (w : Ω → ℝ) (x : ℕ → Ω → Bool) (a k n₀ : ℕ) (hn : n₀ ≤ 2 ^ towerExp a 0) (ω : Ω) :
    min (missSet w x n₀ ω).card a + ∑ i ∈ range k, (if QuietWindow w x a i ω then 0 else 1) ≤
      (missSet w x (2 ^ towerExp a k) ω).card := by
  induction k with
  | zero =>
    rw [range_zero, sum_empty, add_zero]
    exact (min_le_left _ _).trans (card_le_card (missSet_mono w x hn ω))
  | succ k ih =>
    rw [sum_range_succ]
    have hsub := missSet_mono w x (Nat.pow_le_pow_right (by norm_num : 0 < 2) (towerExp_lt a k).le) ω
    have hle := card_le_card hsub
    by_cases hq : QuietWindow w x a k ω
    · rw [ite_eq_left hq]; omega
    · rw [ite_eq_right hq]
      by_cases he : missSet w x (2 ^ towerExp a (k + 1)) ω = missSet w x (2 ^ towerExp a k) ω
      · have hbig : towerExp a k < (missSet w x (2 ^ towerExp a k) ω).card := by
          by_contra h
          exact hq ⟨not_lt.1 h, he⟩
        have h1 := towerExp_ge a k
        have h2 : ∑ i ∈ range k, (if QuietWindow w x a i ω then 0 else 1) ≤ k := by
          calc _ ≤ ∑ _i ∈ range k, 1 := sum_le_sum fun i _ => by split_ifs <;> omega
            _ = k := by simp
        have h3 := min_le_right (missSet w x n₀ ω).card a
        omega
      · have hss : missSet w x (2 ^ towerExp a k) ω ⊂ missSet w x (2 ^ towerExp a (k + 1)) ω :=
          hsub.ssubset_of_ne fun h => he h.symm
        have := card_lt_card hss
        omega

/-- Inequality (5) of the written proof. -/
theorem expected_mistakes_tower {T : ℕ} {ρ : ℝ} {w : Ω → ℝ} {x : ℕ → Ω → Bool}
    (H : Weighted T ρ w x) (a k : ℕ) (hT : deadline a ≤ T) (hρ : (deadline a : ℝ) * ρ ≤ 1)
    (hk : k = 0 ∨ 2 ^ towerExp a k ≤ T) :
    (a : ℝ) - 12 / 7 + (1 - ρ) * k - 1 / 100 ≤ ∑ ω, w ω * ((missSet w x T ω).card : ℝ) := by
  classical
  have h1 := expected_mistakes_first H a hT hρ
  have hn : deadline a ≤ 2 ^ towerExp a 0 := by
    cases a with
    | zero => simp [deadline]
    | succ a =>
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      simp only [towerExp, pow_succ]; omega
  have h2 : ∀ ω, ((min (missSet w x (deadline a) ω).card a : ℕ) : ℝ) +
      ∑ i ∈ range k, (1 - if QuietWindow w x a i ω then (1 : ℝ) else 0) ≤
      ((missSet w x T ω).card : ℝ) := fun ω => by
    have e : ∑ i ∈ range k, (1 - if QuietWindow w x a i ω then (1 : ℝ) else 0) =
        ((∑ i ∈ range k, (if QuietWindow w x a i ω then 0 else 1) : ℕ) : ℝ) := by
      push_cast
      exact sum_congr rfl fun i _ => by split_ifs <;> norm_num
    rw [e]
    rcases hk with rfl | hk
    · have := (min_le_left (missSet w x (deadline a) ω).card a).trans
        (card_le_card (missSet_mono w x hT ω))
      simpa using this
    · have := (mistakes_ge w x a k (deadline a) hn ω).trans (card_le_card (missSet_mono w x hk ω))
      exact_mod_cast this
  have h3 : ∑ ω, w ω * ((min (missSet w x (deadline a) ω).card a : ℕ) +
      ∑ i ∈ range k, (1 - if QuietWindow w x a i ω then (1 : ℝ) else 0)) =
      ∑ ω, w ω * (min (missSet w x (deadline a) ω).card a : ℕ) +
      ∑ i ∈ range k, (1 - pr w (QuietWindow w x a i)) := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_sub, mul_one, sum_sub_distrib, H.sum_one, pr]
    congr 1
    exact sum_congr rfl fun ω _ => by split_ifs <;> simp
  have h4 : ∑ i ∈ range k, (1 - pr w (QuietWindow w x a i)) ≥
      ∑ i ∈ range k, ((1 - ρ) - 2 * (1 / 2) ^ (i + 10)) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    have hle : 2 ^ towerExp a (i + 1) ≤ T := by
      rcases hk with rfl | hk
      · omega
      · refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hk
        exact (strictMono_nat_of_lt_succ (towerExp_lt a)).monotone (by omega)
    linarith [pr_quietWindow_le H a i hle]
  have h5 : ∑ i ∈ range k, ((1 - ρ) - 2 * (1 / 2 : ℝ) ^ (i + 10)) ≥ (1 - ρ) * k - 1 / 100 := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    have : ∑ i ∈ range k, (1 / 2 : ℝ) ^ (i + 10) ≤ 2 / 1024 := by
      simp only [pow_add]
      rw [← sum_mul, geom_sum_eq (by norm_num)]
      have : (0 : ℝ) < (1 / 2) ^ k := by positivity
      have e : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2) ^ k) := by ring
      rw [e]; norm_num; linarith
    linarith
  have h6 := sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) =>
    mul_le_mul_of_nonneg_left (h2 ω) (H.nonneg ω)
  rw [h3] at h6
  linarith

end PairwiseFairSolventTradingGapSynthesis
