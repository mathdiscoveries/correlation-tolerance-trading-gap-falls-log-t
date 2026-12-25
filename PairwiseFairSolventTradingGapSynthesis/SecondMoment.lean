/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.Gain
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.Pi

/-! # Predictable events are rare

Weighted finite probability spaces with nearly uncorrelated signs, and the two bounds on the probability of an
event on which many signs are determined (Lemmas 1 and 2 of the written proof). -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

variable {Ω : Type} [Fintype Ω]

open Classical in
/-- The weight of the event `X`. -/
noncomputable def pr (w : Ω → ℝ) (X : Ω → Prop) : ℝ := ∑ ω, if X ω then w ω else 0

/-- Probability weights `w` and bits `x 0, …, x (T - 1)` whose signs have product moments at most `ρ` in absolute
value for any two different indices. -/
structure Weighted (T : ℕ) (ρ : ℝ) (w : Ω → ℝ) (x : ℕ → Ω → Bool) : Prop where
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1
  rho_nonneg : 0 ≤ ρ
  pair : ∀ s < T, ∀ t < T, s ≠ t → |∑ ω, w ω * (sign (x s ω) * sign (x t ω))| ≤ ρ

theorem pr_nonneg {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (X : Ω → Prop) : 0 ≤ pr w X :=
  sum_nonneg fun ω _ => by split_ifs <;> [exact hw ω; exact le_rfl]

theorem pr_mono {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {X Y : Ω → Prop} (h : ∀ ω, X ω → Y ω) :
    pr w X ≤ pr w Y :=
  sum_le_sum fun ω _ => by
    by_cases hX : X ω
    · rw [ite_eq_left hX, ite_eq_left (h ω hX)]
    · rw [ite_eq_right hX]; split_ifs <;> [exact hw ω; exact le_rfl]

theorem pr_le_sum {ι : Type} {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (s : Finset ι) {X : Ω → Prop}
    {Y : ι → Ω → Prop} (h : ∀ ω, X ω → ∃ k ∈ s, Y k ω) : pr w X ≤ ∑ k ∈ s, pr w (Y k) := by
  classical
  unfold pr
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have hn : ∀ k ∈ s, (0 : ℝ) ≤ if Y k ω then w ω else 0 := fun k _ => by
    split_ifs <;> [exact hw ω; exact le_rfl]
  by_cases hX : X ω
  · obtain ⟨k, hk, hY⟩ := h ω hX
    rw [ite_eq_left hX]
    refine le_trans (le_of_eq ?_) (single_le_sum hn hk)
    rw [ite_eq_left hY]
  · rw [ite_eq_right hX]; exact sum_nonneg hn

theorem second_moment_le {T : ℕ} {ρ : ℝ} {w : Ω → ℝ} {x : ℕ → Ω → Bool} (H : Weighted T ρ w x)
    (W : Finset ℕ) (hW : ∀ t ∈ W, t < T) (c : ℕ → ℝ) (hc : ∀ t, |c t| = 1) :
    ∑ ω, w ω * (∑ t ∈ W, c t * sign (x t ω)) ^ 2 ≤ W.card + (W.card : ℝ) ^ 2 * ρ := by
  have h1 : ∑ ω, w ω * (∑ t ∈ W, c t * sign (x t ω)) ^ 2 =
      ∑ s ∈ W, ∑ t ∈ W, c s * c t * ∑ ω, w ω * (sign (x s ω) * sign (x t ω)) := by
    simp only [mul_sum]
    rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [h1]
  have h2 : ∀ s ∈ W, ∀ t ∈ W, c s * c t * ∑ ω, w ω * (sign (x s ω) * sign (x t ω)) ≤
      (if s = t then 1 else 0) + ρ := fun s hs t ht => by
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left rfl]
      simp only [sign_mul_self, mul_one, H.sum_one]
      rw [← abs_mul_abs_self (c s), hc]; linarith [H.rho_nonneg]
    · rw [ite_eq_right hst, zero_add]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, hc, hc, one_mul, one_mul]
      exact H.pair s (hW s hs) t (hW t ht) hst
  refine (sum_le_sum fun s hs => sum_le_sum fun t ht => h2 s hs t ht).trans (le_of_eq ?_)
  have h3 : ∀ s ∈ W, ∑ t ∈ W, ((if s = t then (1 : ℝ) else 0) + ρ) = 1 + W.card * ρ := fun s hs => by
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hs, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]; ring

/-- The Chebyshev step that both lemmas share. -/
theorem pr_le_of_sq {T : ℕ} {ρ : ℝ} {w : Ω → ℝ} {x : ℕ → Ω → Bool} (H : Weighted T ρ w x)
    (W : Finset ℕ) (hW : ∀ t ∈ W, t < T) (hW0 : 0 < W.card) (c : ℕ → ℝ) (hc : ∀ t, |c t| = 1)
    (X : Ω → Prop) (hX : ∀ ω, X ω → (∑ t ∈ W, c t * sign (x t ω)) ^ 2 = (W.card : ℝ) ^ 2) :
    pr w X ≤ 1 / W.card + ρ := by
  have hm : (0 : ℝ) < W.card := by exact_mod_cast hW0
  have h1 : pr w X * (W.card : ℝ) ^ 2 ≤ ∑ ω, w ω * (∑ t ∈ W, c t * sign (x t ω)) ^ 2 := by
    rw [pr, sum_mul]
    refine sum_le_sum fun ω _ => ?_
    by_cases h : X ω
    · rw [ite_eq_left h, hX ω h]
    · rw [ite_eq_right h, zero_mul]; exact mul_nonneg (H.nonneg ω) (sq_nonneg _)
  have h2 := h1.trans (second_moment_le H W hW c hc)
  have h3 : (1 / (W.card : ℝ) + ρ) * (W.card : ℝ) ^ 2 = W.card + (W.card : ℝ) ^ 2 * ρ := by
    field_simp
  rw [← h3] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- Lemma 1 of the written proof. -/
theorem pr_le_of_constant {T : ℕ} {ρ : ℝ} {w : Ω → ℝ} {x : ℕ → Ω → Bool} (H : Weighted T ρ w x)
    (W : Finset ℕ) (hW : ∀ t ∈ W, t < T) (hW0 : 0 < W.card) (X : Ω → Prop)
    (hX : ∀ ω ω', X ω → X ω' → ∀ t ∈ W, x t ω = x t ω') : pr w X ≤ 1 / W.card + ρ := by
  by_cases h : ∃ ω₀, X ω₀
  · obtain ⟨ω₀, h0⟩ := h
    refine pr_le_of_sq H W hW hW0 (fun t => sign (x t ω₀)) (fun t => abs_sign _) X fun ω hω => ?_
    congr 1
    rw [sum_congr rfl fun t ht => by rw [hX ω ω₀ hω h0 t ht, sign_mul_self], sum_const, nsmul_eq_mul,
      mul_one]
  · push Not at h
    have : pr w X = 0 := sum_eq_zero fun ω _ => ite_eq_right (h ω)
    rw [this]
    have := H.rho_nonneg
    positivity

/-- Lemma 2 of the written proof. The pieces are the level sets of `key` on the event. -/
theorem pr_le_of_pieces {T : ℕ} {ρ : ℝ} {w : Ω → ℝ} {x : ℕ → Ω → Bool} (H : Weighted T ρ w x)
    (W : Finset ℕ) (hW : ∀ t ∈ W, t < T) (hW0 : 0 < W.card) (X : Ω → Prop) {κ : Type} [DecidableEq κ]
    (F : Finset κ) (key : Ω → κ) (hF : ∀ ω, X ω → key ω ∈ F)
    (hX : ∀ ω ω', X ω → X ω' → key ω = key ω' → ∀ t ∈ W, x t ω = x t ω') :
    pr w X ≤ 2 ^ F.card / W.card + ρ := by
  classical
  let v : ℕ → F → Bool := fun t k => if h : ∃ ω, X ω ∧ key ω = k then x t h.choose else true
  have hv : ∀ ω (h : X ω), ∀ t ∈ W, x t ω = v t ⟨key ω, hF ω h⟩ := fun ω h t ht => by
    have hex : ∃ ω', X ω' ∧ key ω' = key ω := ⟨ω, h, rfl⟩
    simp only [v, dite_eq_left hex]
    exact hX ω _ h hex.choose_spec.1 hex.choose_spec.2.symm t ht
  have hm : (0 : ℝ) < W.card := by exact_mod_cast hW0
  have hc : (Fintype.card (F → Bool) : ℝ) = 2 ^ F.card := by simp
  obtain ⟨b, -, hb⟩ : ∃ b ∈ (univ : Finset (F → Bool)),
      (W.card : ℝ) / 2 ^ F.card ≤ ((W.filter fun t => v t = b).card : ℝ) := by
    apply exists_le_card_fiber_of_nsmul_le_card_of_maps_to (fun _ _ => mem_univ _) univ_nonempty
    rw [nsmul_eq_mul, card_univ, hc, mul_div_cancel₀ _ (by positivity)]
  set W' := W.filter fun t => v t = b
  have hpos : (0 : ℝ) < W'.card := lt_of_lt_of_le (by positivity) hb
  have h1 := pr_le_of_sq H W' (fun t ht => hW t (mem_filter.1 ht).1) (by exact_mod_cast hpos)
    (fun _ => 1) (fun _ => abs_one) X fun ω hω => by
      rw [sum_congr rfl fun t ht => by
        rw [hv ω hω t (mem_filter.1 ht).1, (mem_filter.1 ht).2, one_mul], sum_const, nsmul_eq_mul,
        mul_pow, sq (sign _), sign_mul_self, mul_one]
  have h2 : 1 / (W'.card : ℝ) ≤ 2 ^ F.card / W.card := by
    rw [div_le_div_iff₀ hpos hm, one_mul]
    rw [div_le_iff₀ (by positivity)] at hb
    linarith
  linarith

end PairwiseFairSolventTradingGapSynthesis
