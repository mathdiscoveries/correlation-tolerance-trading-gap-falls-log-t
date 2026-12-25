/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.BaseStage
public import PairwiseFairSolventTradingGapSynthesis.PhaseTwo
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The parameters of the two phases

The sizes of the epochs, the amounts of absorption, and the invariants that carry the construction from one epoch
to the next (Step 7 of the written proof, with the simpler block counts `K_(j+1) = 2^(K_j)`). -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

/-- The tower `2^(2^(i+1)), 2^(2^(2^(i+1))), …`. The epoch `j = 0, 1, 2, …` of the second phase has
`tower i (j + 1)` blocks if the first phase has `i + 2` epochs. -/
def tower (i : ℕ) : ℕ → ℕ
  | 0 => 2 ^ 2 ^ (i + 1)
  | j + 1 => 2 ^ tower i j

theorem two_mul_add_six_le {t : ℕ} (ht : 4 ≤ t) : 2 * t + 6 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

theorem thirteen_mul_le {t : ℕ} (ht : 7 ≤ t) : 13 * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

theorem four_le_two_pow {i : ℕ} (hi : 1 ≤ i) : 4 ≤ 2 ^ (i + 1) :=
  Nat.pow_le_pow_right (n := 2) (i := 2) (by norm_num) (by omega)

theorem tower_ge {i : ℕ} (hi : 1 ≤ i) : ∀ j, 2 ^ (j + 4) ≤ tower i j
  | 0 => Nat.pow_le_pow_right (by norm_num) (by simpa using four_le_two_pow hi)
  | j + 1 => by
    refine Nat.pow_le_pow_right (by norm_num) (le_trans ?_ (tower_ge hi j))
    have : j + 4 < 2 ^ (j + 4) := Nat.lt_two_pow_self
    omega

theorem tower_ge_add (i : ℕ) : ∀ j, 2 ^ i + j ≤ tower i j
  | 0 => by
    have : 2 ^ (i + 1) < 2 ^ 2 ^ (i + 1) := Nat.lt_two_pow_self
    have : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [tower]; omega
  | j + 1 => by
    have h1 := tower_ge_add i j
    have h2 : tower i j < 2 ^ tower i j := Nat.lt_two_pow_self
    simp only [tower]; omega

theorem Stage.next_card (S : Stage) (E : Epoch S) :
    Fintype.card (S.next E).Ω = Fintype.card S.Ω * E.K := by
  have : Fintype.card (S.next E).Ω = Fintype.card (S.Ω × Fin E.K) := rfl
  rw [this, Fintype.card_prod, Fintype.card_fin]

/-! ## The first phase -/

/-- The stage after `n` epochs of the first phase. -/
structure First (n : ℕ) (S : Stage) : Prop where
  one : PhaseOne S (2 ^ 2 ^ n)
  card : Fintype.card S.Ω = 2 ^ (2 ^ n + n + 7)
  D_le : S.D ≤ 2 ^ (2 ^ n + 6)

theorem first_base : First 0 baseStage where
  one := base_phaseOne
  card := card_coord_two
  D_le := by simp [Stage.D, baseStage]

theorem First.step {n : ℕ} {S : Stage} (P : First n S) :
    ∃ E : Epoch S, E.K = 2 * 2 ^ 2 ^ n ∧ First (n + 1) (S.next E) := by
  obtain ⟨E, hK, -, hE⟩ := P.one.step rfl
  have e : 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by rw [← pow_add, pow_succ]; ring_nf
  refine ⟨E, hK, by rw [e]; exact hE, ?_, ?_⟩
  · rw [S.next_card, P.card, hK,
      show 2 ^ (n + 1) + (n + 1) + 7 = (2 ^ n + n + 7) + 1 + 2 ^ n by rw [pow_succ]; ring, pow_add _ _ (2 ^ n),
      pow_add _ _ 1]
    ring
  · have h1 := P.D_le
    have h2 : 2 ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (n := 2) (i := 1) (by norm_num) Nat.one_le_two_pow
    rw [pow_add] at h1 ⊢
    rw [S.next_D, hK, e]
    nlinarith

/-! ## The second phase -/

/-- The stage after `i + 2` epochs of the first phase and `j` epochs of the second one: `m` outcomes are not
absorbed for each class shift and each sign. The last two bounds keep the absorbed part between
`ρ - (9/8) 2^(-j)` and `ρ (1 - 2^(-j))`, as parts of all outcomes. -/
def Second (ρ : ℝ) (i j : ℕ) (S : Stage) : Prop :=
  ∃ m : ℕ, PhaseTwo ρ S m ∧ S.D ≤ tower i (j + 1) ∧
    8 * (tower i j : ℝ) ≤ m * (ρ * (1 / 2) ^ j) ^ 2 ∧
    (1 - ρ * (1 - (1 / 2) ^ j)) * Fintype.card S.Ω ≤ 8 * m ∧
    8 * m ≤ (1 - ρ + 9 / 8 * (1 / 2) ^ j) * Fintype.card S.Ω

theorem PhaseOne.count {S : Stage} {M : ℕ} (P : PhaseOne S M) (hM : 0 < M) {m : ℕ}
    (hm : Fintype.card S.Ω = 8 * m) (v : Fin 4) :
    (univ.filter fun ω => Live S v ω ∧ S.s ω = true).card = m := by
  obtain ⟨k, hu, hs, ⟨w, hw⟩, -⟩ := P.coords
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := hw fun _ => 1
  have h2 := hw fun c => if c.1 = v then (if h8 1 c.2.1 = true then 1 else 0) else 0
  have h3 : ∑ A, (if h8 1 A = true then (1 : ℝ) else 0) = 4 := by
    rw [sum_boole, show (univ.filter fun A => h8 1 A = true).card = 4 by decide +kernel]; norm_num
  rw [sum_coord] at h1 h2
  simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one, hm] at h1
  have h4 : ∑ u : Fin 4, ∑ A : Fin 8, ∑ _q : Bool, ∑ _z : Fin (2 * M),
      (if u = v then (if h8 1 A = true then (1 : ℝ) else 0) else 0) = 16 * M := by
    have : ∀ u : Fin 4, ∑ A : Fin 8, ∑ _q : Bool, ∑ _z : Fin (2 * M),
        (if u = v then (if h8 1 A = true then (1 : ℝ) else 0) else 0) =
        if u = v then 16 * (M : ℝ) else 0 := fun u => by
      simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      split_ifs
      · rw [← mul_sum, ← mul_sum, h3]; push_cast; ring
      · simp
    simp only [this, sum_ite_eq', mem_univ, ite_true]
  replace h2 := h2.trans (congrArg (w * ·) h4)
  have h5 : ((univ.filter fun ω => Live S v ω ∧ S.s ω = true).card : ℝ) =
      ∑ ω, if (k ω).1 = v then (if h8 1 (k ω).2.1 = true then (1 : ℝ) else 0) else 0 := by
    rw [← sum_boole]
    refine sum_congr rfl fun ω _ => ?_
    simp only [Live, P.abs_false, true_and, hu, hs]
    by_cases h : S.u ω = v <;> simp [h]
  rw [← h5] at h2
  push_cast at h1
  have : ((univ.filter fun ω => Live S v ω ∧ S.s ω = true).card : ℝ) = m := by rw [h2]; linarith
  exact_mod_cast this

theorem First.toSecond {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {i : ℕ} (hi : 1 ≤ i)
    (hρ : 1 ≤ ρ * 2 ^ 2 ^ i) {S : Stage} (P : First (i + 2) S) : Second ρ i 0 S := by
  have hc : Fintype.card S.Ω = 8 * 2 ^ (2 ^ (i + 2) + (i + 2) + 4) := by rw [P.card]; ring
  have hcR : (Fintype.card S.Ω : ℝ) = 8 * ((2 ^ (2 ^ (i + 2) + (i + 2) + 4) : ℕ) : ℝ) := by
    rw [hc]; push_cast; ring
  have hN : (0 : ℝ) < Fintype.card S.Ω := by exact_mod_cast Fintype.card_pos
  refine ⟨2 ^ (2 ^ (i + 2) + (i + 2) + 4), ⟨P.one.good, ⟨P.one.fair.1, fun t t' h h' => ?_⟩,
    P.one.count (by positivity) hc⟩, P.D_le.trans ?_, ?_, ?_, ?_⟩
  · refine (P.one.fair.2 t t' h h').trans ?_
    rw [zero_mul]; positivity
  · refine Nat.pow_le_pow_right (by norm_num) ?_
    have := two_mul_add_six_le (four_le_two_pow hi)
    simp only [tower]
    rw [show 2 ^ (i + 2) = 2 * 2 ^ (i + 1) by rw [pow_succ 2 (i + 1)]; ring]
    exact this
  · have e1 : ((2 ^ (2 ^ (i + 2) + (i + 2) + 4) : ℕ) : ℝ) =
        2 ^ 2 ^ (i + 1) * (2 ^ 2 ^ i) ^ 2 * 2 ^ (i + 6) := by
      push_cast
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    have e2 : (1 : ℝ) ≤ (ρ * 2 ^ 2 ^ i) ^ 2 := one_le_pow₀ hρ
    have e3 : (8 : ℝ) ≤ 2 ^ (i + 6) := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (i + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [e1]
    simp only [tower, pow_zero, mul_one]
    push_cast
    have e4 : (0 : ℝ) < 2 ^ 2 ^ (i + 1) := by positivity
    calc (8 : ℝ) * 2 ^ 2 ^ (i + 1) ≤ 2 ^ (i + 6) * 2 ^ 2 ^ (i + 1) := by nlinarith
      _ ≤ 2 ^ (i + 6) * 2 ^ 2 ^ (i + 1) * (ρ * 2 ^ 2 ^ i) ^ 2 :=
          le_mul_of_one_le_right (by positivity) e2
      _ = _ := by ring
  · rw [← hcR]; simp
  · rw [← hcR]; norm_num; nlinarith

/-- The numbers `a_j` of Step 7 of the written proof. -/
theorem exists_absorb {ρ h N m E : ℝ} {K : ℕ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hN0 : 0 < N) (hm0 : 0 < m) (hmN : 8 * m ≤ N) (hE0 : 0 ≤ E) (hE : 8 * E ≤ m * (ρ * h) ^ 2)
    (hEh : 16 ≤ E * h) (hKh : 16 ≤ K * h) (hlo : (1 - ρ * (1 - h)) * N ≤ 8 * m) :
    ∃ a : ℕ, a ≤ K ∧ 8 * (K : ℝ) ≤ m * (K - a) * (ρ * (h / 2)) ^ 2 ∧
      (1 - ρ * (1 - h / 2)) * (N * K) ≤ 8 * (m * (K - a)) ∧
      8 * (m * (K - a)) ≤ (1 - ρ + 9 / 8 * (h / 2)) * (N * K) := by
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  obtain ⟨p, hp⟩ : ∃ p, p = ρ * (1 - h / 2) := ⟨_, rfl⟩
  have hρh : ρ * h ≤ h := mul_le_of_le_one_left hh0.le h1
  have hp1 : p ≤ 1 - h / 2 := by rw [hp]; exact mul_le_of_le_one_left (by linarith) h1
  have hpp : ρ * (1 - h) ≤ p := by rw [hp]; exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have h8m : 0 < 8 * m := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - (1 - p) * N / (8 * m) := ⟨_, rfl⟩
  have hqm : 8 * m * (1 - q) = (1 - p) * N := by
    rw [hq, sub_sub_cancel]; exact mul_div_cancel₀ _ h8m.ne'
  have h1p : h / 2 ≤ 1 - p := by linarith
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg, div_le_one h8m]
    exact (mul_le_mul_of_nonneg_right (by linarith) hN0.le).trans hlo
  have hq1 : 1 - p ≤ 1 - q := by
    rw [hq, sub_sub_cancel, le_div_iff₀ h8m]
    exact mul_le_mul_of_nonneg_left hmN (by linarith)
  have ha1 : (⌊(K : ℝ) * q⌋₊ : ℝ) ≤ K * q := Nat.floor_le (by positivity)
  have ha2 : (K : ℝ) * q < ⌊(K : ℝ) * q⌋₊ + 1 := Nat.lt_floor_add_one _
  generalize ⌊(K : ℝ) * q⌋₊ = a at ha1 ha2
  have hKa : (K : ℝ) * (1 - q) ≤ K - a := by linarith
  have hKa' : (K : ℝ) - a ≤ K * (1 - q) + 1 := by linarith
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · have : (a : ℝ) ≤ K := ha1.trans (mul_le_of_le_one_right hKR (by linarith))
    exact_mod_cast this
  · have h3 : (K : ℝ) * (h / 2) ≤ K - a :=
      (mul_le_mul_of_nonneg_left (h1p.trans hq1) hKR).trans hKa
    have h4 : 2 * E ≤ m * (ρ * h) ^ 2 / 4 := by linarith
    calc 8 * (K : ℝ) ≤ E * h * K := mul_le_mul_of_nonneg_right (by linarith) hKR
      _ = 2 * E * (K * (h / 2)) := by ring
      _ ≤ (m * (ρ * h) ^ 2 / 4) * (K - a) := mul_le_mul h4 h3 (by positivity) (by linarith)
      _ = _ := by ring
  · calc (1 - ρ * (1 - h / 2)) * (N * K) = K * (8 * m * (1 - q)) := by rw [hqm, hp]; ring
      _ = 8 * m * (K * (1 - q)) := by ring
      _ ≤ 8 * m * (K - a) := mul_le_mul_of_nonneg_left hKa h8m.le
      _ = _ := by ring
  · calc 8 * (m * (K - a)) = 8 * m * (K - a) := by ring
      _ ≤ 8 * m * (K * (1 - q) + 1) := mul_le_mul_of_nonneg_left hKa' h8m.le
      _ = K * (8 * m * (1 - q)) + 8 * m := by ring
      _ ≤ K * ((1 - p) * N) + N := by rw [hqm]; linarith
      _ ≤ K * ((1 - p) * N) + N * (K * h / 16) := by
          have := mul_le_mul_of_nonneg_left hKh hN0.le
          linarith
      _ = (1 - p + h / 16) * (N * K) := by ring
      _ ≤ (1 - ρ + 9 / 8 * (h / 2)) * (N * K) :=
          mul_le_mul_of_nonneg_right (by rw [hp]; linarith) (by positivity)

/-- The last estimate in the proof of Claim H. -/
theorem carrier_condition {E K D : ℕ} {x : ℝ} (hK : K = 2 ^ E) (hE : (16 : ℝ) ≤ E) (hD : D ≤ K)
    (hx : 8 * (E : ℝ) ≤ x) : 8 * ((D + 4 * K : ℕ) : ℝ) * Real.exp (-(x / 2)) < 1 := by
  have h3 : ((D + 4 * K : ℕ) : ℝ) ≤ 5 * K := by
    have : D + 4 * K ≤ 5 * K := by omega
    exact_mod_cast this
  have h4 : (K : ℝ) ≤ Real.exp E := by
    rw [hK, Nat.cast_pow, ← mul_one ((E : ℕ) : ℝ), Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
    have := Real.add_one_le_exp (1 : ℝ)
    push_cast; linarith
  have h5 : Real.exp (-(x / 2)) ≤ Real.exp (-(4 * E)) := Real.exp_le_exp.2 (by linarith)
  have h6 : 48 < Real.exp (3 * E) := by linarith [Real.add_one_le_exp (3 * (E : ℝ))]
  calc 8 * ((D + 4 * K : ℕ) : ℝ) * Real.exp (-(x / 2))
      ≤ 8 * (5 * Real.exp E) * Real.exp (-(4 * E)) :=
        mul_le_mul (by linarith) h5 (Real.exp_pos _).le (by positivity)
    _ = 40 * Real.exp (-(3 * E)) := by
        rw [show -(3 * (E : ℝ)) = E + -(4 * E) by ring, Real.exp_add]; ring
    _ < 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]; linarith

theorem Second.step {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {i j : ℕ} (hi : 1 ≤ i)
    (hρ : 1 ≤ ρ * 2 ^ 2 ^ i) {S : Stage} (P : Second ρ i j S) :
    ∃ E : Epoch S, E.K = tower i (j + 1) ∧ Second ρ i (j + 1) (S.next E) := by
  obtain ⟨m, P, hD, hx, hlo, -⟩ := P
  unfold Second
  have hT2 : tower i (j + 1 + 1) = 2 ^ tower i (j + 1) := rfl
  have hT1 : tower i (j + 1) = 2 ^ tower i j := rfl
  have hge := tower_ge hi j
  have hadd := tower_ge_add i j
  rw [hT2]
  generalize tower i (j + 1) = K at *
  generalize tower i j = E at *
  have hhs : ((1 : ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
  rw [hhs]
  have hh0 : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have hh1 : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hh2 : ((1 : ℝ) / 2) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
  generalize ((1 : ℝ) / 2) ^ j = h at *
  have hN0 : (0 : ℝ) < Fintype.card S.Ω := by exact_mod_cast Fintype.card_pos
  have hE4 : (16 : ℝ) * 2 ^ j ≤ E := by
    calc (16 : ℝ) * 2 ^ j = ((2 ^ (j + 4) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast hge
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have hE16 : (16 : ℝ) ≤ E := by linarith
  have hEh : 16 ≤ E * h := by
    have := mul_le_mul_of_nonneg_right hE4 hh0.le
    calc (16 : ℝ) = 16 * 2 ^ j * h := by linear_combination (-16) * hh2
      _ ≤ _ := this
  have hKE : (E : ℝ) ≤ K := by
    rw [hT1]; exact_mod_cast (Nat.lt_two_pow_self (n := E)).le
  have hKR : (0 : ℝ) < K := by linarith
  have hKpos : 0 < K := by exact_mod_cast hKR
  have hKh : 16 ≤ K * h := hEh.trans (mul_le_mul_of_nonneg_right hKE hh0.le)
  have hη0 : 0 < ρ * h := by positivity
  have hm0R : (0 : ℝ) < m := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg (ρ * h))
    linarith
  have hmN : 8 * (m : ℝ) ≤ Fintype.card S.Ω := by
    have := card_absorbed P.good P.count
    have h3 : (0 : ℝ) ≤ ∑ ω, if S.abs ω = true then (1 : ℝ) else 0 :=
      sum_nonneg fun ω _ => by split_ifs <;> norm_num
    linarith
  -- the block count is large compared with the reciprocal of the correlation
  have hKη : 1 ≤ 2 * K * (ρ * h) := by
    have h3 : (2 : ℝ) ^ 2 ^ i * 2 ^ j ≤ K := by
      rw [← pow_add, hT1]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hadd
    have h4 : 1 ≤ K * (ρ * h) := by
      calc (1 : ℝ) ≤ ρ * 2 ^ 2 ^ i := hρ
        _ = 2 ^ 2 ^ i * 2 ^ j * (ρ * h) := by linear_combination (-(ρ * 2 ^ 2 ^ i)) * hh2
        _ ≤ K * (ρ * h) := mul_le_mul_of_nonneg_right h3 hη0.le
    linarith
  obtain ⟨a, haK, ha1, ha2, ha3⟩ :=
    exists_absorb h0 h1 hh0 hh1 hN0 hm0R hmN (Nat.cast_nonneg E) hx hEh hKh hlo
  obtain ⟨F, hFK, -, hF⟩ := P.step (by exact_mod_cast hm0R) hη0 K hKpos
    (by have h3 := mul_le_mul_of_nonneg_right hmN hη0.le
        linarith) hKη (carrier_condition hT1 hE16 hD hx) a
  have hcast : ((m * (K - a) : ℕ) : ℝ) = m * (K - a) := by rw [Nat.cast_mul, Nat.cast_sub haK]
  have hcard : (Fintype.card (S.next F).Ω : ℝ) = Fintype.card S.Ω * K := by
    rw [S.next_card, hFK, Nat.cast_mul]
  refine ⟨F, hFK, m * (K - a), hF, ?_, ?_, ?_, ?_⟩
  · rw [S.next_D, hFK]
    have h3 : 7 ≤ K := by
      have : (7 : ℝ) ≤ K := by linarith
      exact_mod_cast this
    have := thirteen_mul_le h3
    omega
  · rw [hcast]; exact ha1
  · rw [hcast, hcard]; exact ha2
  · rw [hcast, hcard]; exact ha3

end PairwiseFairSolventTradingGapSynthesis
