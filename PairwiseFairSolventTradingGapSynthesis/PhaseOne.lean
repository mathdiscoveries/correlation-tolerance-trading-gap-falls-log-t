/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.Epoch
public import PairwiseFairSolventTradingGapSynthesis.Hadamard

/-! # The exactly uncorrelated epochs

The invariant of the first phase and the step from one epoch to the next (Step 6 of the written proof). The
characters `⟨b, z⟩` are replaced by the rows of a Hadamard sign table, and the class of a triple is `u + j`
modulo 4. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

theorem sum_eq_zero_of_neg {α : Type} [Fintype α] (φ : α → α) (hφ : ∀ a, φ (φ a) = a) (F : α → ℝ)
    (h : ∀ a, F (φ a) = -F a) : ∑ a, F a = 0 := by
  have h1 : ∑ a, F (φ a) = ∑ a, F a := Equiv.sum_comp (Function.Involutive.toPerm φ hφ) F
  rw [sum_congr rfl fun a _ => h a, sum_neg_distrib] at h1
  linarith

/-- The sign table of the characters on three bits: the parity of the common 1-bits of `a` and `A`. -/
def h8 (a A : Fin 8) : Bool :=
  !(((a.val &&& A.val).testBit 0 ^^ (a.val &&& A.val).testBit 1) ^^ (a.val &&& A.val).testBit 2)

theorem h8_orthogonal : ∀ a a' : Fin 8, a ≠ a' → ∑ A, sign (h8 a A) * sign (h8 a' A) = 0 := by
  intro a a' h
  have key : ∀ a a' : Fin 8, a ≠ a' → (univ.filter fun A => (h8 a A == h8 a' A) = true).card = 4 := by
    decide +kernel
  simp only [← sign_beq]
  have h1 : ∀ A, sign (h8 a A == h8 a' A) = 2 * (if (h8 a A == h8 a' A) = true then 1 else 0) - 1 :=
    fun A => by cases (h8 a A == h8 a' A) <;> norm_num [sign]
  simp only [h1, sum_sub_distrib, ← mul_sum, sum_boole, key a a' h]
  norm_num

/-- The coordinates of a state of the first phase: the class shift `u`, the three bits `A`, the fresh bit `q` and
the label `z` in a set of `2 M` elements. -/
abbrev Coord (M : ℕ) : Type := Fin 4 × Fin 8 × Bool × Fin (2 * M)

/-- The row of the table `h8` that belongs to the triple `(b, j)`: `j` for `b = 0` and `4 + j` otherwise. -/
def row (b : ℕ) (j : Fin 4) : Fin 8 := if b = 0 then ⟨j, by omega⟩ else ⟨4 + j, by omega⟩

/-- The carrier of the triple `(b, j)` in the first phase. -/
def carrier {M : ℕ} (H : ℕ → Fin (2 * M) → Bool) (b : ℕ) (j : Fin 4) (k : Coord M) : Bool :=
  k.2.2.1 == (h8 (row b j) k.2.1 == H b k.2.2.2)

theorem row_eq {b b' : ℕ} {j j' : Fin 4} (h : row b j = row b' j') :
    j = j' ∧ (b = 0 ↔ b' = 0) := by
  unfold row at h
  split_ifs at h with h1 h2 h2 <;> simp only [Fin.mk.injEq] at h
  · exact ⟨Fin.ext h, by simp [h1, h2]⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), by simp [h1, h2]⟩

section sums

variable {M : ℕ}

theorem sum_coord (F : Coord M → ℝ) : ∑ k, F k = ∑ u, ∑ A, ∑ q, ∑ z, F (u, A, q, z) := by
  simp only [Fintype.sum_prod_type]

theorem sum_coord_q (F : Coord M → ℝ) (h : ∀ u A q z, F (u, A, !q, z) = -F (u, A, q, z)) :
    ∑ k, F k = 0 :=
  sum_eq_zero_of_neg (fun k => (k.1, k.2.1, !k.2.2.1, k.2.2.2)) (fun k => by simp) F
    fun k => h k.1 k.2.1 k.2.2.1 k.2.2.2

theorem sum_coord_A (F : Coord M → ℝ) (h : ∀ u q z, ∑ A, F (u, A, q, z) = 0) : ∑ k, F k = 0 := by
  rw [sum_coord]
  refine sum_eq_zero fun u _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun q _ => ?_
  rw [sum_comm]
  exact sum_eq_zero fun z _ => h u q z

theorem sum_coord_z (F : Coord M → ℝ) (h : ∀ u A q, ∑ z, F (u, A, q, z) = 0) : ∑ k, F k = 0 := by
  rw [sum_coord]
  exact sum_eq_zero fun u _ => sum_eq_zero fun A _ => sum_eq_zero fun q _ => h u A q

end sums

/-- The invariant of the first phase: the stage is exactly fair, nothing is absorbed, the state has uniform
coordinates, and every earlier move is orthogonal to every later carrier. -/
structure PhaseOne (S : Stage) (M : ℕ) : Prop where
  good : S.Good
  fair : S.Fair 0
  abs_false : ∀ ω, S.abs ω = false
  coords : ∃ k : S.Ω → Coord M, (∀ ω, (k ω).1 = S.u ω) ∧ (∀ ω, S.s ω = h8 1 (k ω).2.1) ∧
    (∃ m : ℝ, ∀ f : Coord M → ℝ, ∑ ω, f (k ω) = m * ∑ c, f c) ∧
    ∀ H, IsHadamard (2 * M) H → ∀ t < S.D, ∀ b < 2 * M, ∀ j : Fin 4,
      ∀ h : Fin 4 → Fin (2 * M) → ℝ, (b ≠ 0 → ∀ u z z', h u z = h u z') →
        ∑ ω, sign (S.r t ω) * sign (carrier H b j (k ω)) * h (k ω).1 (k ω).2.2.2 = 0

/-- The true class of a triple as a function of the class shift `u`, two switches and the index `j`. -/
def cls (u j : Fin 4) (hit rep : Bool) : Fin 4 :=
  if u + j = 0 ∧ hit = true then 2 else if u + j = 2 ∧ rep = true then 0 else u + j

theorem sum_cls (χ : Fin 4 → ℝ) (hχ : ∑ κ, χ κ = 0) (j : Fin 4) (hit rep : Bool) :
    ∑ u, χ (cls u j hit rep) =
      ((if hit = true then 1 else 0) - (if rep = true then 1 else 0)) * (χ 2 - χ 0) := by
  rw [Fin.sum_univ_four] at hχ ⊢
  have e : ∀ u j : Fin 4, ∀ hit rep, cls u j hit rep =
    if u + j = 0 ∧ hit = true then 2 else if u + j = 2 ∧ rep = true then 0 else u + j :=
    fun _ _ _ _ => rfl
  fin_cases j <;> cases hit <;> cases rep <;>
    simp [cls, show (3 : Fin 4) + 1 = 0 from rfl, show (2 : Fin 4) + 2 = 0 from rfl,
      show (2 : Fin 4) + 3 = 1 from rfl, show (3 : Fin 4) + 2 = 1 from rfl,
      show (3 : Fin 4) + 3 = 2 from rfl, show (1 : Fin 4) + 3 = 0 from rfl,
      show (1 : Fin 4) + 1 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl] <;> linarith

theorem sum_pat_pair (e e' : ℕ) (he : e < 3) (he' : e' < 3) (hne : e ≠ e') :
    ∑ κ, sign (pat κ e) * sign (pat κ e') = 0 := by
  interval_cases e <;> interval_cases e' <;>
    first | exact absurd rfl hne | (rw [Fin.sum_univ_four]; norm_num [pat, sign])

theorem Epoch.real_eq_cls {S : Stage} (E : Epoch S) (b : ℕ) (j : Fin 4) (ω : S.Ω) (y : ℕ) :
    E.real b j ω y = cls (S.u ω) j (decide (y = b)) (E.repair b ω y) := by
  simp only [Epoch.real, Epoch.pred, cls, decide_eq_true_eq]

theorem sum_sign_mul_bool {M : ℕ} (G : Fin M → ℝ) :
    ∑ q : Bool × Fin M, sign q.1 * G q.2 = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sign, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul,
    sum_neg_distrib]
  ring

/-- **One epoch of the first phase** (Claim E of the written proof). -/
theorem PhaseOne.step {S : Stage} {M k : ℕ} (P : PhaseOne S M) (hM : M = 2 ^ k) :
    ∃ E : Epoch S, E.K = 2 * M ∧ E.a = 0 ∧ PhaseOne (S.next E) (M * M) := by
  obtain ⟨κ, hu, hs, ⟨m, hm⟩, horth⟩ := P.coords
  have hM0 : 0 < 2 * M := by rw [hM]; positivity
  obtain ⟨H, hH⟩ : ∃ H, IsHadamard (2 * M) H := by
    have e : 2 ^ (k + 1) = 2 * M := by rw [hM, pow_succ]; ring
    exact e ▸ exists_isHadamard (k + 1)
  let z₀ : Fin (2 * M) := ⟨0, hM0⟩
  let E : Epoch S := ⟨2 * M, hM0, fun b j ω => carrier H b j (κ ω), true,
    fun ω => decide ((κ ω).2.2.2 = z₀), 0⟩
  -- the class as a function of the coordinates
  let rep : ℕ → Fin (2 * M) → ℕ → Bool := fun b z y =>
    if b = 0 then decide (z = z₀) else decide (y + 1 = b)
  have hrep : ∀ b, b ≠ 0 → ∀ z z' y, rep b z y = rep b z' y := fun b hb z z' y => by simp [rep, hb]
  have hmove : ∀ i ω y, E.move i ω y = (carrier H (i / 12) (tri i) (κ ω) ==
      pat (cls (κ ω).1 (tri i) (decide (y = i / 12)) (rep (i / 12) (κ ω).2.2.2 y)) (i % 3)) := by
    intro i ω y
    rw [Epoch.move, P.abs_false ω, E.real_eq_cls, hu]
    simp only [Bool.false_eq_true, ite_false]
    rfl
  have hnew : ∀ i (x : (S.next E).Ω), (S.next E).r (S.D + i) x = E.move i x.1 x.2 :=
    fun i x => S.next_r_new E i x
  have hsplit : ∀ F : S.Ω → Fin (2 * M) → ℝ,
      ∑ x : (S.next E).Ω, F x.1 x.2 = ∑ y : Fin (2 * M), ∑ ω, F ω y := fun F =>
    (Fintype.sum_prod_type (fun x : S.Ω × Fin (2 * M) => F x.1 x.2)).trans sum_comm
  have hD : (S.next E).D = S.D + 12 * (2 * M) := S.next_D E
  -- the moves of the new epoch are odd in the fresh bit
  have hodd : ∀ (b : ℕ) (j : Fin 4) (u : Fin 4) (A : Fin 8) (q : Bool) (z : Fin (2 * M)),
      sign (carrier H b j (u, A, !q, z)) = -sign (carrier H b j (u, A, q, z)) := by
    intro b j u A q z
    simp only [carrier, sign_beq, sign_not]; ring
  have hmean : ∀ i, ∑ x : (S.next E).Ω, sign ((S.next E).r (S.D + i) x) = 0 := by
    intro i
    simp only [hnew, hmove]
    rw [hsplit fun ω y => sign (carrier H (i / 12) (tri i) (κ ω) ==
      pat (cls (κ ω).1 (tri i) (decide ((y : ℕ) = i / 12)) (rep (i / 12) (κ ω).2.2.2 y)) (i % 3))]
    refine sum_eq_zero fun y _ => ?_
    rw [hm fun c => sign (carrier H (i / 12) (tri i) c ==
      pat (cls c.1 (tri i) (decide ((y : ℕ) = i / 12)) (rep (i / 12) c.2.2.2 y)) (i % 3))]
    rw [sum_coord_q _ fun u A q z => by simp only [sign_beq, hodd]; ring, mul_zero]
  have holdnew : ∀ t < S.D, ∀ i < 12 * (2 * M),
      ∑ x : (S.next E).Ω, sign ((S.next E).r t x) * sign ((S.next E).r (S.D + i) x) = 0 := by
    intro t ht i hi
    simp only [hnew, hmove, S.next_r_old E ht]
    rw [hsplit fun ω y => sign (S.r t ω) * sign (carrier H (i / 12) (tri i) (κ ω) ==
      pat (cls (κ ω).1 (tri i) (decide ((y : ℕ) = i / 12)) (rep (i / 12) (κ ω).2.2.2 y)) (i % 3))]
    refine sum_eq_zero fun y _ => ?_
    have h := horth H hH t ht (i / 12) (by omega) (tri i) (fun u z =>
      sign (pat (cls u (tri i) (decide ((y : ℕ) = i / 12)) (rep (i / 12) z y)) (i % 3)))
      fun hb u z z' => by rw [hrep _ hb z z']
    rw [← h]
    exact sum_congr rfl fun ω _ => by rw [sign_beq]; ring
  have hnewnew : ∀ i i', i < i' → i' < 12 * (2 * M) →
      ∑ x : (S.next E).Ω, sign ((S.next E).r (S.D + i) x) * sign ((S.next E).r (S.D + i') x) = 0 := by
    intro i i' hii hi'
    simp only [hnew, hmove]
    rw [hsplit fun ω y => sign (carrier H (i / 12) (tri i) (κ ω) ==
      pat (cls (κ ω).1 (tri i) (decide ((y : ℕ) = i / 12)) (rep (i / 12) (κ ω).2.2.2 y)) (i % 3)) *
      sign (carrier H (i' / 12) (tri i') (κ ω) ==
      pat (cls (κ ω).1 (tri i') (decide ((y : ℕ) = i' / 12)) (rep (i' / 12) (κ ω).2.2.2 y)) (i' % 3))]
    refine (sum_congr rfl fun (y : Fin (2 * M)) _ => hm fun c => sign (carrier H (i / 12) (tri i) c ==
      pat (cls c.1 (tri i) (decide ((y : ℕ) = i / 12)) (rep (i / 12) c.2.2.2 y)) (i % 3)) *
      sign (carrier H (i' / 12) (tri i') c ==
      pat (cls c.1 (tri i') (decide ((y : ℕ) = i' / 12)) (rep (i' / 12) c.2.2.2 y)) (i' % 3))).trans ?_
    rw [← mul_sum]
    by_cases hrow : row (i / 12) (tri i) = row (i' / 12) (tri i')
    · obtain ⟨hj, hb0⟩ := row_eq hrow
      by_cases hb : i / 12 = i' / 12
      · -- the same triple
        have hdiv : i / 3 = i' / 3 := by
          have := congrArg Fin.val hj
          simp only [tri, Fin.ofNat] at this
          omega
        have hne : i % 3 ≠ i' % 3 := by omega
        rw [← hb, ← hj]
        set b := i / 12 with hbdef
        set j := tri i
        set χ : Fin 4 → ℝ := fun c => sign (pat c (i % 3)) * sign (pat c (i' % 3)) with hχ
        have hχ0 : ∑ c, χ c = 0 :=
          sum_pat_pair _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hne
        have e1 : ∀ y : Fin (2 * M), ∑ c : Coord M, sign (carrier H b j c ==
            pat (cls c.1 j (decide ((y : ℕ) = b)) (rep b c.2.2.2 y)) (i % 3)) *
            sign (carrier H b j c ==
            pat (cls c.1 j (decide ((y : ℕ) = b)) (rep b c.2.2.2 y)) (i' % 3)) =
            16 * ∑ z, ((if (y : ℕ) = b then 1 else 0) - (if rep b z y = true then 1 else 0)) *
              (χ 2 - χ 0) := by
          intro y
          have e2 : ∀ c : Coord M, sign (carrier H b j c ==
              pat (cls c.1 j (decide ((y : ℕ) = b)) (rep b c.2.2.2 y)) (i % 3)) *
              sign (carrier H b j c ==
              pat (cls c.1 j (decide ((y : ℕ) = b)) (rep b c.2.2.2 y)) (i' % 3)) =
              χ (cls c.1 j (decide ((y : ℕ) = b)) (rep b c.2.2.2 y)) := fun c => by
            simp only [sign_beq, hχ]
            linear_combination (sign (pat (cls c.1 j (decide ((y : ℕ) = b)) (rep b c.2.2.2 y)) (i % 3)) *
              sign (pat (cls c.1 j (decide ((y : ℕ) = b)) (rep b c.2.2.2 y)) (i' % 3))) *
              sign_mul_self (carrier H b j c)
          simp only [e2]
          rw [sum_coord]
          simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
          rw [← mul_sum, ← mul_sum, sum_comm]
          have e3 : ∀ z, ∑ u, χ (cls u j (decide ((y : ℕ) = b)) (rep b z y)) =
              ((if (y : ℕ) = b then 1 else 0) - (if rep b z y = true then 1 else 0)) * (χ 2 - χ 0) :=
            fun z => by rw [sum_cls χ hχ0]; simp only [decide_eq_true_eq]
          simp only [e3]
          push_cast; ring
        rw [sum_congr rfl fun y _ => e1 y, ← mul_sum]
        simp only [← sum_mul, sum_sub_distrib]
        have hbM : b < 2 * M := by omega
        have c1 : ∑ y : Fin (2 * M), ∑ _z : Fin (2 * M), (if (y : ℕ) = b then (1 : ℝ) else 0) =
            2 * M := by
          rw [sum_comm]
          have : ∀ y : Fin (2 * M), ((y : ℕ) = b) ↔ y = ⟨b, hbM⟩ := fun y =>
            ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
          simp only [this, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          push_cast; ring
        have c2 : ∑ y : Fin (2 * M), ∑ z : Fin (2 * M), (if rep b z y = true then (1 : ℝ) else 0) =
            2 * M := by
          by_cases h0 : b = 0
          · simp only [rep, h0, ite_true, decide_eq_true_eq, sum_ite_eq', mem_univ, sum_const,
              card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            push_cast; ring
          · rw [sum_comm]
            have : ∀ y : Fin (2 * M), ((y : ℕ) + 1 = b) ↔ y = ⟨b - 1, by omega⟩ := fun y =>
              ⟨fun h => Fin.ext (by simp only; omega), fun h => by rw [h]; simp only; omega⟩
            simp only [rep, h0, ite_false, decide_eq_true_eq, this, sum_ite_eq', mem_univ, ite_true,
              sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            push_cast; ring
        rw [c1, c2]; ring
      · -- different blocks, both after the first
        have hb1 : i / 12 ≠ 0 := fun h => hb (by rw [h, hb0.1 h])
        have hb2 : i' / 12 ≠ 0 := fun h => hb1 (hb0.2 h)
        rw [sum_eq_zero fun y _ => sum_coord_z _ fun u A q => ?_, mul_zero]
        have h1 := hH.2 (i / 12) (i' / 12) (by omega) (by omega) hb
        calc _ = ∑ z, (sign q * sign (h8 (row (i / 12) (tri i)) A) *
              sign (pat (cls u (tri i) (decide ((y : ℕ) = i / 12)) (rep (i / 12) z₀ y)) (i % 3)) *
              (sign q * sign (h8 (row (i' / 12) (tri i')) A) *
              sign (pat (cls u (tri i') (decide ((y : ℕ) = i' / 12)) (rep (i' / 12) z₀ y))
                (i' % 3)))) * (sign (H (i / 12) z) * sign (H (i' / 12) z)) := by
              refine sum_congr rfl fun z _ => ?_
              rw [hrep _ hb1 z z₀, hrep _ hb2 z z₀]
              simp only [carrier, sign_beq]; ring
          _ = 0 := by rw [← mul_sum, h1, mul_zero]
    · rw [sum_eq_zero fun y _ => sum_coord_A _ fun u q z => ?_, mul_zero]
      have h1 := h8_orthogonal _ _ hrow
      calc _ = ∑ A, (sign q * sign (H (i / 12) z) *
            sign (pat (cls u (tri i) (decide ((y : ℕ) = i / 12)) (rep (i / 12) z y)) (i % 3)) *
            (sign q * sign (H (i' / 12) z) *
            sign (pat (cls u (tri i') (decide ((y : ℕ) = i' / 12)) (rep (i' / 12) z y))
              (i' % 3)))) * (sign (h8 (row (i / 12) (tri i)) A) *
              sign (h8 (row (i' / 12) (tri i')) A)) := by
            refine sum_congr rfl fun A _ => ?_
            simp only [carrier, sign_beq]; ring
        _ = 0 := by rw [← mul_sum, h1, mul_zero]
  refine ⟨E, rfl, rfl, P.good.next E, ⟨fun t ht => ?_, fun t t' htt ht' => ?_⟩, fun x => ?_, ?_⟩
  · by_cases h : t < S.D
    · simp only [S.next_r_old E h]
      rw [hsplit fun ω _ => sign (S.r t ω)]
      exact sum_eq_zero fun y _ => P.fair.1 t h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 h)
      exact hmean i
  · have key : ∑ x : (S.next E).Ω, sign ((S.next E).r t x) * sign ((S.next E).r t' x) = 0 := by
      by_cases h' : t' < S.D
      · simp only [S.next_r_old E h', S.next_r_old E (htt.trans h')]
        rw [hsplit fun ω _ => sign (S.r t ω) * sign (S.r t' ω)]
        refine sum_eq_zero fun y _ => ?_
        have := P.fair.2 t t' htt h'
        rw [zero_mul] at this
        exact abs_nonpos_iff.1 this
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 h')
        rw [hD] at ht'
        by_cases h : t < S.D
        · exact holdnew t h i' (by omega)
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 h)
          exact hnewnew i i' (by omega) (by omega)
    rw [key, abs_zero, zero_mul]
  · change (S.abs x.1 || decide ((x.2 : ℕ) < 0)) = false
    rw [P.abs_false]; simp
  · have ey : Fin (2 * M) ≃ Bool × Fin M := Fintype.equivOfCardEq (by simp)
    have ez : Fin (2 * M) × Fin M ≃ Fin (2 * (M * M)) := Fintype.equivOfCardEq (by simp; ring)
    refine ⟨fun x => ((κ x.1).1, (κ x.1).2.1, (ey x.2).1, ez ((κ x.1).2.2.2, (ey x.2).2)),
      fun x => hu x.1, fun x => hs x.1, ⟨2 * m, fun f => ?_⟩, fun H' _ t ht b _ j h _ => ?_⟩
    · rw [hsplit fun ω y => f ((κ ω).1, (κ ω).2.1, (ey y).1, ez ((κ ω).2.2.2, (ey y).2))]
      refine (sum_congr rfl fun (y : Fin (2 * M)) _ =>
        hm fun c => f (c.1, c.2.1, (ey y).1, ez (c.2.2.2, (ey y).2))).trans ?_
      rw [← mul_sum]
      suffices h : ∑ y : Fin (2 * M), ∑ c : Coord M, f (c.1, c.2.1, (ey y).1, ez (c.2.2.2, (ey y).2)) =
          2 * ∑ c, f c by rw [h]; ring
      refine (ey.sum_comp fun q => ∑ c : Coord M, f (c.1, c.2.1, q.1, ez (c.2.2.2, q.2))).trans ?_
      rw [sum_comm, sum_coord, sum_coord, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun A _ => ?_
      simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      congr 1
      simp only [Fintype.sum_prod_type]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← ez.sum_comp, Fintype.sum_prod_type]
    · by_cases hold : t < S.D
      · simp only [S.next_r_old E hold]
        refine (Fintype.sum_prod_type (fun x : S.Ω × Fin (2 * M) => sign (S.r t x.1) *
          sign (carrier H' b j ((κ x.1).1, (κ x.1).2.1, (ey x.2).1, ez ((κ x.1).2.2.2, (ey x.2).2))) *
          h (κ x.1).1 (ez ((κ x.1).2.2.2, (ey x.2).2)))).trans ?_
        refine sum_eq_zero fun ω _ => ?_
        simp only
        rw [ey.sum_comp fun q => sign (S.r t ω) *
          sign (carrier H' b j ((κ ω).1, (κ ω).2.1, q.1, ez ((κ ω).2.2.2, q.2))) *
          h (κ ω).1 (ez ((κ ω).2.2.2, q.2))]
        rw [← sum_sign_mul_bool fun q : Fin M => sign (S.r t ω) * (sign (h8 (row b j) (κ ω).2.1) *
          sign (H' b (ez ((κ ω).2.2.2, q)))) * h (κ ω).1 (ez ((κ ω).2.2.2, q))]
        exact sum_congr rfl fun q _ => by simp only [carrier, sign_beq]; ring
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 hold)
        simp only [hnew, hmove]
        rw [hsplit fun ω y => sign (carrier H (i / 12) (tri i) (κ ω) ==
          pat (cls (κ ω).1 (tri i) (decide ((y : ℕ) = i / 12)) (rep (i / 12) (κ ω).2.2.2 y))
            (i % 3)) *
          sign (carrier H' b j ((κ ω).1, (κ ω).2.1, (ey y).1, ez ((κ ω).2.2.2, (ey y).2))) *
          h (κ ω).1 (ez ((κ ω).2.2.2, (ey y).2))]
        refine sum_eq_zero fun y _ => ?_
        rw [hm fun c => sign (carrier H (i / 12) (tri i) c ==
          pat (cls c.1 (tri i) (decide ((y : ℕ) = i / 12)) (rep (i / 12) c.2.2.2 y)) (i % 3)) *
          sign (carrier H' b j (c.1, c.2.1, (ey y).1, ez (c.2.2.2, (ey y).2))) *
          h c.1 (ez (c.2.2.2, (ey y).2))]
        rw [sum_coord_q _ fun u A q z => by simp only [sign_beq, hodd]; ring, mul_zero]

end PairwiseFairSolventTradingGapSynthesis
