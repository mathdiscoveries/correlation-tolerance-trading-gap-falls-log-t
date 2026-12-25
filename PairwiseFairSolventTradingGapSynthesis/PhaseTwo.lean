/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.PhaseOne
public import PairwiseFairSolventTradingGapSynthesis.Chernoff

/-! # The nearly uncorrelated epochs

The choice of the carriers (Claim H of the written proof, with the carriers chosen one after the other) and one
epoch of the second phase, after which part of the outcomes is absorbed (Steps 8 and 9). -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

/-- The outcomes that are not absorbed and have the class shift `v`. -/
def Live (S : Stage) (v : Fin 4) (ω : S.Ω) : Prop := S.abs ω = false ∧ S.u ω = v

instance (S : Stage) (v : Fin 4) : DecidablePred (Live S v) := fun _ => by
  unfold Live; infer_instance

/-- The invariant of the second phase: the stage is `ρ`-fair, and `m` outcomes are not absorbed for each class
shift and each value of the sign `s`. The field states it for `s` up, and `flip` gives the other half. -/
structure PhaseTwo (ρ : ℝ) (S : Stage) (m : ℕ) : Prop where
  good : S.Good
  fair : S.Fair ρ
  count : ∀ v, (univ.filter fun ω => Live S v ω ∧ S.s ω = true).card = m

section

variable {S : Stage}

theorem live_flip (H : S.Good) (v : Fin 4) (ω : S.Ω) : Live S v (S.flip ω) ↔ Live S v ω := by
  unfold Live; rw [H.abs_flip, H.u_flip]

theorem sum_flip (H : S.Good) (F : S.Ω → ℝ) : ∑ ω, F (S.flip ω) = ∑ ω, F ω :=
  Equiv.sum_comp (Function.Involutive.toPerm S.flip H.flip_flip) F

/-- The average over the sign `s` in the proof of Claim H. -/
theorem sum_live_eq (H : S.Good) (v : Fin 4) (F : S.Ω → ℝ) :
    ∑ ω, (if Live S v ω then F ω else 0) =
      ∑ ω, if Live S v ω ∧ S.s ω = true then F ω + F (S.flip ω) else 0 := by
  have h1 : ∀ ω, (if Live S v ω then F ω else 0) =
      (if Live S v ω ∧ S.s ω = true then F ω else 0) +
        (if Live S v ω ∧ S.s ω = false then F ω else 0) := fun ω => by
    by_cases h : Live S v ω <;> cases S.s ω <;> simp [h]
  have h2 : ∑ ω, (if Live S v ω ∧ S.s ω = false then F ω else 0) =
      ∑ ω, if Live S v ω ∧ S.s ω = true then F (S.flip ω) else 0 := by
    rw [← sum_flip H]
    refine sum_congr rfl fun ω _ => ?_
    simp only [live_flip H, H.s_flip, Bool.not_eq_false']
  rw [sum_congr rfl fun ω _ => h1 ω, sum_add_distrib, h2, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp

theorem exists_carrier {m : ℕ} (H : S.Good)
    (hm : ∀ v, (univ.filter fun ω => Live S v ω ∧ S.s ω = true).card = m) (hm0 : 0 < m) {η : ℝ}
    (hη : 0 < η) (L : ℕ) (G : ℕ → S.Ω → Bool) (hL : 8 * (L : ℝ) * Real.exp (-(m * η ^ 2 / 2)) < 1) :
    ∃ W : S.Ω → Bool, (∀ ω, W (S.flip ω) = !W ω) ∧ ∀ n < L, ∀ v,
      |∑ ω, if Live S v ω then sign (G n ω) * sign (W ω) else 0| ≤ 2 * m * η := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨g, hg⟩ := exists_signs (ι := S.Ω) (range L ×ˢ (univ : Finset (Fin 4)))
    (fun k ω => if Live S k.2 ω ∧ S.s ω = true then sign (G k.1 ω) - sign (G k.1 (S.flip ω)) else 0)
    (V := 4 * m) (l := 2 * m * η) (by positivity)
    (fun k _ => by
      calc ∑ ω, (if Live S k.2 ω ∧ S.s ω = true then sign (G k.1 ω) - sign (G k.1 (S.flip ω))
            else 0) ^ 2 ≤ ∑ ω, if Live S k.2 ω ∧ S.s ω = true then (4 : ℝ) else 0 := by
            refine sum_le_sum fun ω _ => ?_
            split_ifs
            · cases G k.1 ω <;> cases G k.1 (S.flip ω) <;> norm_num [sign]
            · norm_num
        _ = 4 * m := by rw [← sum_filter, sum_const, hm, nsmul_eq_mul]; ring)
    (by
      rw [card_product, card_range, card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt (le_of_eq ?_) hL
      push_cast
      rw [show (2 * (m : ℝ) * η) ^ 2 / (2 * (4 * m)) = m * η ^ 2 / 2 by field_simp; ring]
      ring)
    (by positivity)
  refine ⟨fun ω => if S.s ω then g ω else !g (S.flip ω), fun ω => ?_, fun n hn v => ?_⟩
  · simp only [H.s_flip, H.flip_flip]
    cases S.s ω <;> simp
  · have h := hg (n, v) (by simp [hn])
    rw [sum_live_eq H]
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    simp only
    split_ifs with h1 h2 h3
    · simp only [H.s_flip, h1.2] at h3; simp at h3
    · simp only [H.flip_flip, sign_not]; ring
    · exact absurd h1.2 h2
    · exact absurd h1.2 h2
    · simp

/-- **Claim H** of the written proof: the choice of all carriers of one epoch. -/
theorem exists_carriers {m : ℕ} (H : S.Good)
    (hm : ∀ v, (univ.filter fun ω => Live S v ω ∧ S.s ω = true).card = m) (hm0 : 0 < m) {η : ℝ}
    (hη : 0 < η) (N : ℕ) (hN : 8 * ((S.D + N : ℕ) : ℝ) * Real.exp (-(m * η ^ 2 / 2)) < 1) :
    ∃ W : ℕ → S.Ω → Bool, ∀ n < N, (∀ ω, W n (S.flip ω) = !W n ω) ∧
      (∀ t < S.D, ∀ v, |∑ ω, if Live S v ω then sign (S.r t ω) * sign (W n ω) else 0| ≤ 2 * m * η) ∧
      ∀ n' < n, ∀ v, |∑ ω, if Live S v ω then sign (W n' ω) * sign (W n ω) else 0| ≤ 2 * m * η := by
  induction N with
  | zero => exact ⟨fun _ _ => true, fun n hn => absurd hn (by omega)⟩
  | succ N ih =>
    have hexp := Real.exp_pos (-(m * η ^ 2 / 2))
    have hle : 8 * ((S.D + N : ℕ) : ℝ) * Real.exp (-(m * η ^ 2 / 2)) < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hexp.le) hN
      push_cast; linarith
    obtain ⟨W, hW⟩ := ih hle
    obtain ⟨W', hodd, hW'⟩ := exists_carrier H hm hm0 hη (S.D + N)
      (fun t => if t < S.D then S.r t else W (t - S.D)) hle
    refine ⟨fun n => if n < N then W n else W', fun n hn => ?_⟩
    by_cases hnN : n < N
    · obtain ⟨h1, h2, h3⟩ := hW n hnN
      simp only [hnN, ite_true]
      exact ⟨h1, h2, fun n' hn' v => by simpa only [hn'.trans hnN, ite_true] using h3 n' hn' v⟩
    · simp only [hnN, ite_false]
      refine ⟨hodd, fun t ht v => ?_, fun n' hn' v => ?_⟩
      · have := hW' t (by omega) v
        simpa only [ht, ite_true] using this
      · have hlt : n' < N := by omega
        have := hW' (S.D + n') (by omega) v
        simpa only [Nat.not_lt.2 (Nat.le_add_right S.D n'), ite_false, Nat.add_sub_cancel_left, hlt,
          ite_true] using this

/-- The average given the class shift in Step 9 of the written proof. -/
theorem sum_unabsorbed (F : S.Ω → ℝ) :
    ∑ ω, (if S.abs ω = false then F ω else 0) = ∑ v, ∑ ω, if Live S v ω then F ω else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : S.abs ω = false
  · simp [Live, h]
  · simp [Live, h]

theorem sum_unabsorbed_shift {m : ℕ} (H : S.Good)
    (hm : ∀ v, (univ.filter fun ω => Live S v ω ∧ S.s ω = true).card = m) (f : Fin 4 → ℝ) :
    ∑ ω, (if S.abs ω = false then f (S.u ω) else 0) = 2 * m * ∑ v, f v := by
  rw [sum_unabsorbed, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_live_eq H]
  calc _ = ∑ ω, if Live S v ω ∧ S.s ω = true then 2 * f v else 0 := by
        refine sum_congr rfl fun ω _ => ?_
        by_cases h : Live S v ω ∧ S.s ω = true
        · rw [ite_eq_left h, ite_eq_left h, H.u_flip, h.1.2]; ring
        · rw [ite_eq_right h, ite_eq_right h]
    _ = 2 * m * f v := by rw [← sum_filter, sum_const, hm, nsmul_eq_mul]; ring

theorem card_absorbed {m : ℕ} (H : S.Good)
    (hm : ∀ v, (univ.filter fun ω => Live S v ω ∧ S.s ω = true).card = m) :
    ∑ ω, (if S.abs ω = true then (1 : ℝ) else 0) = Fintype.card S.Ω - 8 * m := by
  have h1 := sum_unabsorbed_shift H hm fun _ => 1
  have h2 : ∑ ω : S.Ω, ((if S.abs ω = true then (1 : ℝ) else 0) +
      if S.abs ω = false then 1 else 0) = Fintype.card S.Ω := by
    rw [sum_congr rfl fun ω _ => show ((if S.abs ω = true then (1 : ℝ) else 0) +
      if S.abs ω = false then 1 else 0) = 1 by cases S.abs ω <;> simp]
    simp
  rw [sum_add_distrib, h1] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  push_cast at h2
  linarith

theorem unabsorbed_bound {X W : S.Ω → Bool} {l : ℝ} (h : Fin 4 → ℝ) (hh : ∀ v, |h v| ≤ 1)
    (hb : ∀ v, |∑ ω, if Live S v ω then sign (X ω) * sign (W ω) else 0| ≤ l) :
    |∑ ω, if S.abs ω = false then sign (X ω) * sign (W ω) * h (S.u ω) else 0| ≤ 4 * l := by
  rw [sum_unabsorbed]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _v : Fin 4, l := by
        refine sum_le_sum fun v _ => ?_
        have e : ∑ ω, (if Live S v ω then sign (X ω) * sign (W ω) * h (S.u ω) else 0) =
            h v * ∑ ω, if Live S v ω then sign (X ω) * sign (W ω) else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun ω _ => ?_
          by_cases hl : Live S v ω
          · rw [ite_eq_left hl, ite_eq_left hl, hl.2]; ring
          · rw [ite_eq_right hl, ite_eq_right hl, mul_zero]
        rw [e, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hh v)).trans (hb v)
    _ = 4 * l := by simp

end

/-- **One epoch of the second phase** (Steps 8 and 9 of the written proof). Here `η` bounds the correlations of
the carriers, `K` is the number of blocks and `a` the number of absorbing labels. -/
theorem PhaseTwo.step {ρ : ℝ} {S : Stage} {m : ℕ} (P : PhaseTwo ρ S m) (hm0 : 0 < m) {η : ℝ}
    (hη : 0 < η) (K : ℕ) (hK : 0 < K) (hρ : (Fintype.card S.Ω : ℝ) - 8 * m + 8 * m * η ≤
      ρ * Fintype.card S.Ω) (hKη : 1 ≤ 2 * K * η)
    (hch : 8 * ((S.D + 4 * K : ℕ) : ℝ) * Real.exp (-(m * η ^ 2 / 2)) < 1) (a : ℕ) :
    ∃ E : Epoch S, E.K = K ∧ E.a = a ∧ PhaseTwo ρ (S.next E) (m * (K - a)) := by
  have H := P.good
  obtain ⟨W, hW⟩ := exists_carriers H P.count hm0 hη (4 * K) hch
  let E : Epoch S := ⟨K, hK, fun b j => W (4 * b + j), false, fun _ => false, a⟩
  have hmove : ∀ i ω y, E.move i ω y = if S.abs ω = true then S.s ω else
      (W (i / 3) ω == pat (cls (S.u ω) (tri i) (decide (y = i / 12)) false) (i % 3)) := by
    intro i ω y
    rw [Epoch.move, E.real_eq_cls]
    have h1 : 4 * (i / 12) + ((tri i : Fin 4) : ℕ) = i / 3 := by simp only [tri, Fin.ofNat]; omega
    change (if S.abs ω = true then S.s ω else (W (4 * (i / 12) + ((tri i : Fin 4) : ℕ)) ω == _)) = _
    rw [h1]; rfl
  have hnew : ∀ i (x : (S.next E).Ω), (S.next E).r (S.D + i) x = E.move i x.1 x.2 :=
    fun i x => S.next_r_new E i x
  have hsplit : ∀ F : S.Ω → Fin K → ℝ,
      ∑ x : (S.next E).Ω, F x.1 x.2 = ∑ y : Fin K, ∑ ω, F ω y := fun F =>
    (Fintype.sum_prod_type (fun x : S.Ω × Fin K => F x.1 x.2)).trans sum_comm
  have hD : (S.next E).D = S.D + 12 * K := S.next_D E
  have hcard : (Fintype.card (S.next E).Ω : ℝ) = Fintype.card S.Ω * K := by
    have : Fintype.card (S.next E).Ω = Fintype.card (S.Ω × Fin K) := rfl
    rw [this, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hpm : ∀ b : Bool, |sign b| ≤ 1 := fun b => (abs_sign b).le
  -- the absorbed outcomes contribute at most their number
  have habs : ∀ F : S.Ω → ℝ, (∀ ω, |F ω| ≤ 1) →
      |∑ ω, F ω| ≤ Fintype.card S.Ω - 8 * m + |∑ ω, if S.abs ω = false then F ω else 0| := by
    intro F hF
    have e : ∑ ω, F ω = ∑ ω, (if S.abs ω = true then F ω else 0) +
        ∑ ω, if S.abs ω = false then F ω else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by cases S.abs ω <;> simp
    rw [e, ← card_absorbed H P.count]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun ω _ => ?_)) le_rfl)
    split_ifs
    · exact hF ω
    · simp
  have hbound : ∀ F : S.Ω → Fin K → ℝ, (∀ ω y, |F ω y| ≤ 1) →
      (∀ y, |∑ ω, if S.abs ω = false then F ω y else 0| ≤ 4 * (2 * m * η)) →
      |∑ y, ∑ ω, F ω y| ≤ ρ * Fintype.card (S.next E).Ω := by
    intro F hF hb
    calc |∑ y, ∑ ω, F ω y| ≤ ∑ _y : Fin K, ((Fintype.card S.Ω : ℝ) - 8 * m + 8 * m * η) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
          have := habs (fun ω => F ω y) fun ω => hF ω y
          linarith [hb y]
      _ = K * ((Fintype.card S.Ω : ℝ) - 8 * m + 8 * m * η) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ K * (ρ * Fintype.card S.Ω) := mul_le_mul_of_nonneg_left hρ hKR.le
      _ = _ := by rw [hcard]; ring
  have hprod : ∀ b b' : Bool, |sign b * sign b'| ≤ 1 := fun b b' => by
    rw [abs_mul, abs_sign, abs_sign, one_mul]
  refine ⟨E, rfl, rfl, H.next E, ⟨fun t ht => ?_, fun t t' htt ht' => ?_⟩, fun v => ?_⟩
  · by_cases h : t < S.D
    · simp only [S.next_r_old E h]
      rw [hsplit fun ω _ => sign (S.r t ω)]
      exact sum_eq_zero fun y _ => P.fair.1 t h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 h)
      simp only [hnew]
      rw [hsplit fun ω y => sign (E.move i ω y)]
      refine sum_eq_zero fun y _ => sum_eq_zero_of_neg S.flip H.flip_flip _ fun ω => ?_
      rw [hD] at ht
      simp only [hmove, H.abs_flip, H.u_flip, H.s_flip, (hW (i / 3) (by omega)).1]
      split_ifs
      · exact sign_not _
      · simp only [sign_beq, sign_not]; ring
  · by_cases h' : t' < S.D
    · simp only [S.next_r_old E h', S.next_r_old E (htt.trans h')]
      rw [hsplit fun ω _ => sign (S.r t ω) * sign (S.r t' ω), sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, abs_mul, abs_of_pos hKR, hcard]
      have := mul_le_mul_of_nonneg_left (P.fair.2 t t' htt h') hKR.le
      linarith
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 h')
      rw [hD] at ht'
      have hi' : i' / 3 < 4 * K := by omega
      by_cases h : t < S.D
      · simp only [hnew, S.next_r_old E h]
        rw [hsplit fun ω y => sign (S.r t ω) * sign (E.move i' ω y)]
        refine hbound _ (fun _ _ => hprod _ _) fun y => ?_
        have hb := unabsorbed_bound (X := S.r t) (W := W (i' / 3))
          (fun v => sign (pat (cls v (tri i') (decide ((y : ℕ) = i' / 12)) false) (i' % 3)))
          (fun _ => hpm _) ((hW (i' / 3) hi').2.1 t h)
        refine le_trans (le_of_eq ?_) hb
        congr 1
        refine sum_congr rfl fun ω _ => ?_
        by_cases ha : S.abs ω = false
        · simp only [hmove, ha, ite_true, Bool.false_eq_true, ite_false, sign_beq]; ring
        · rw [ite_eq_right ha, ite_eq_right ha]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 h)
        simp only [hnew]
        rw [hsplit fun ω y => sign (E.move i ω y) * sign (E.move i' ω y)]
        by_cases hn : i / 3 = i' / 3
        · -- the same triple
          have hb : i / 12 = i' / 12 := by omega
          have hj : tri i = tri i' := by simp only [tri, hn]
          set χ : Fin 4 → ℝ := fun c => sign (pat c (i % 3)) * sign (pat c (i' % 3)) with hχ
          have hχ0 : ∑ c, χ c = 0 :=
            sum_pat_pair _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by omega)
          have e1 : ∀ y : Fin K, ∑ ω, (if S.abs ω = false then
              sign (E.move i ω y) * sign (E.move i' ω y) else 0) =
              2 * m * ((if (y : ℕ) = i' / 12 then 1 else 0) * (χ 2 - χ 0)) := by
            intro y
            have h1 := sum_unabsorbed_shift H P.count fun v =>
              χ (cls v (tri i') (decide ((y : ℕ) = i' / 12)) false)
            rw [sum_cls χ hχ0] at h1
            simp only [decide_eq_true_eq, Bool.false_eq_true, ite_false, sub_zero] at h1
            rw [← h1]
            refine sum_congr rfl fun ω _ => ?_
            by_cases ha : S.abs ω = false
            · simp only [hmove, ha, ite_true, Bool.false_eq_true, ite_false, sign_beq, hn, hb, hj, hχ]
              linear_combination (sign (pat (cls (S.u ω) (tri i') (decide ((y : ℕ) = i' / 12)) false)
                (i % 3)) * sign (pat (cls (S.u ω) (tri i') (decide ((y : ℕ) = i' / 12)) false)
                (i' % 3))) * sign_mul_self (W (i' / 3) ω)
            · rw [ite_eq_right ha, ite_eq_right ha]
          have hχ2 : |χ 2 - χ 0| ≤ 2 := by
            refine (abs_sub _ _).trans ?_
            linarith [hprod (pat 2 (i % 3)) (pat 2 (i' % 3)), hprod (pat 0 (i % 3)) (pat 0 (i' % 3))]
          have hblk : i' / 12 < K := by omega
          have e2 : ∑ y : Fin K, (if (y : ℕ) = i' / 12 then (1 : ℝ) else 0) = 1 := by
            have : ∀ y : Fin K, ((y : ℕ) = i' / 12) ↔ y = ⟨i' / 12, hblk⟩ := fun y =>
              ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
            simp only [this, sum_ite_eq', mem_univ, ite_true]
          have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          calc _ ≤ ∑ y : Fin K, ((Fintype.card S.Ω : ℝ) - 8 * m +
                2 * m * ((if (y : ℕ) = i' / 12 then 1 else 0) * 2)) := by
                refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
                refine (habs _ fun ω => hprod _ _).trans (add_le_add le_rfl ?_)
                rw [e1 y, abs_mul (2 * (m : ℝ)), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m), abs_mul]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                split_ifs
                · rw [abs_one]; linarith
                · simp
            _ = K * ((Fintype.card S.Ω : ℝ) - 8 * m) + 4 * m := by
                rw [sum_add_distrib, ← mul_sum, ← sum_mul, e2]; simp; ring
            _ ≤ K * ((Fintype.card S.Ω : ℝ) - 8 * m + 8 * m * η) := by
                have := mul_le_mul_of_nonneg_left hKη (by positivity : (0 : ℝ) ≤ 4 * m)
                linarith
            _ ≤ K * (ρ * Fintype.card S.Ω) := mul_le_mul_of_nonneg_left hρ hKR.le
            _ = _ := by rw [hcard]; ring
        · refine hbound _ (fun _ _ => hprod _ _) fun y => ?_
          have hb := unabsorbed_bound (X := W (i / 3)) (W := W (i' / 3))
            (fun v => sign (pat (cls v (tri i) (decide ((y : ℕ) = i / 12)) false) (i % 3)) *
              sign (pat (cls v (tri i') (decide ((y : ℕ) = i' / 12)) false) (i' % 3)))
            (fun _ => hprod _ _) ((hW (i' / 3) hi').2.2 (i / 3) (by omega))
          refine le_trans (le_of_eq ?_) hb
          congr 1
          refine sum_congr rfl fun ω _ => ?_
          by_cases ha : S.abs ω = false
          · simp only [hmove, ha, ite_true, Bool.false_eq_true, ite_false, sign_beq]; ring
          · rw [ite_eq_right ha, ite_eq_right ha]
  · have h1 : (univ.filter fun y : Fin K => a ≤ (y : ℕ)).card = K - a := by
      have h2 : ((univ.filter fun y : Fin K => a ≤ (y : ℕ)).map Fin.valEmbedding) = Ico a K := by
        ext y
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
        exact ⟨by rintro ⟨x, h, rfl⟩; exact ⟨h, x.2⟩, fun h => ⟨⟨y, h.2⟩, h.1, rfl⟩⟩
      rw [← card_map, h2, Nat.card_Ico]
    rw [← P.count v, ← h1, ← card_product]
    have key : ∀ x : (S.next E).Ω, (Live (S.next E) v x ∧ (S.next E).s x = true) ↔
        (Live S v x.1 ∧ S.s x.1 = true) ∧ a ≤ (x.2 : ℕ) := fun x => by
      change (((S.abs x.1 || decide ((x.2 : ℕ) < a)) = false ∧ S.u x.1 = v) ∧ S.s x.1 = true) ↔
        ((S.abs x.1 = false ∧ S.u x.1 = v) ∧ S.s x.1 = true) ∧ a ≤ (x.2 : ℕ)
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      tauto
    refine card_bij (fun x _ => (x.1, x.2)) (fun x hx => ?_) (fun x _ x' _ h => h) fun x hx => ?_
    · have := (key x).1 (mem_filter.1 hx).2
      exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, this.1⟩, mem_filter.2 ⟨mem_univ _, this.2⟩⟩
    · have h := mem_product.1 hx
      exact ⟨x, mem_filter.2 ⟨mem_univ _, (key x).2 ⟨(mem_filter.1 h.1).2, (mem_filter.1 h.2).2⟩⟩, rfl⟩

end PairwiseFairSolventTradingGapSynthesis
