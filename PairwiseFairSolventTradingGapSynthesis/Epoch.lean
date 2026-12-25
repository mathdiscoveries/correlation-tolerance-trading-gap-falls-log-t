/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.PathGain
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-! # Stages and epochs of the construction

A stage is a finite uniform sample space with the moves and positions of the first dates. An epoch adds blocks
of twelve dates and one uniform label. The file proves that an epoch keeps the pathwise form, the causality of
the positions, and the property that the past reveals the state (Claim F and the causality part of Step 8 of
the written proof). Dates are counted from 0. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset

/-- A stage of the construction. The sample space `Ω` carries the uniform law. There are `20 + 12 B` dates, with
the moves `r t` and the positions `p t`. The flag `abs` marks the absorbed outcomes, `s` is the sign that an
absorbed path repeats, `u` is the class shift, and `flip` is a symmetry that reverses `s`. -/
structure Stage where
  Ω : Type
  [fin : Fintype Ω]
  [dec : DecidableEq Ω]
  [ne : Nonempty Ω]
  B : ℕ
  r : ℕ → Ω → Bool
  p : ℕ → Ω → Option Bool
  abs : Ω → Bool
  s : Ω → Bool
  u : Ω → Fin 4
  flip : Ω → Ω

attribute [instance] Stage.fin Stage.dec Stage.ne

/-- The number of dates of a stage. -/
def Stage.D (S : Stage) : ℕ := 20 + 12 * S.B

/-- The pathwise properties that every stage has. -/
structure Stage.Good (S : Stage) : Prop where
  path : ∀ ω, PathOK (4 * S.B) (fun t => S.r t ω) (fun t => S.p t ω)
  causal : ∀ t < S.D, ∀ ω ω', (∀ i < t, S.r i ω = S.r i ω') → S.p t ω = S.p t ω'
  known : ∀ ω ω', (∀ i < S.D, S.r i ω = S.r i ω') →
    S.s ω = S.s ω' ∧ S.abs ω = S.abs ω' ∧ (S.abs ω = false → ω = ω')
  flip_flip : ∀ ω, S.flip (S.flip ω) = ω
  u_flip : ∀ ω, S.u (S.flip ω) = S.u ω
  abs_flip : ∀ ω, S.abs (S.flip ω) = S.abs ω
  s_flip : ∀ ω, S.s (S.flip ω) = !S.s ω

/-- The data of an epoch: `K` blocks, the carriers `W b j` of the triples, the switch `ex` and the event `g` for
the repairs that make an epoch exactly uncorrelated, and the number `a` of absorbing labels. -/
structure Epoch (S : Stage) where
  K : ℕ
  hK : 0 < K
  W : ℕ → Fin 4 → S.Ω → Bool
  ex : Bool
  g : S.Ω → Bool
  a : ℕ

/-- The pattern of the class `κ` at the date `e = 0, 1, 2` of a triple: all up for the class 0, and one down move
at the date `κ - 1` for the classes 1, 2, 3. -/
def pat (κ : Fin 4) (e : ℕ) : Bool := !decide ((κ : ℕ) = e + 1)

variable {S : Stage}

/-- The repair event of the block `b`. -/
def Epoch.repair (E : Epoch S) (b : ℕ) (ω : S.Ω) (y : ℕ) : Bool :=
  E.ex && (if b = 0 then E.g ω else decide (y + 1 = b))

/-- The predicted class of the triple `(b, j)`. -/
def Epoch.pred (E : Epoch S) (b : ℕ) (j : Fin 4) (ω : S.Ω) (y : ℕ) : Fin 4 :=
  if S.u ω + j = 2 ∧ E.repair b ω y = true then 0 else S.u ω + j

/-- The true class of the triple `(b, j)`. -/
def Epoch.real (E : Epoch S) (b : ℕ) (j : Fin 4) (ω : S.Ω) (y : ℕ) : Fin 4 :=
  if S.u ω + j = 0 ∧ y = b then 2 else E.pred b j ω y

/-- The index `j` of the triple that contains the date `i` of an epoch. -/
def tri (i : ℕ) : Fin 4 := Fin.ofNat 4 (i / 3)

/-- The move at the date `i` of the epoch. -/
def Epoch.move (E : Epoch S) (i : ℕ) (ω : S.Ω) (y : ℕ) : Bool :=
  if S.abs ω then S.s ω else E.W (i / 12) (tri i) ω == pat (E.real (i / 12) (tri i) ω y) (i % 3)

/-- The position at the date `i` of the epoch. -/
def Epoch.pos (E : Epoch S) (i : ℕ) (ω : S.Ω) (y : ℕ) : Bool :=
  if S.abs ω then S.s ω else E.W (i / 12) (tri i) ω == pat (E.pred (i / 12) (tri i) ω y) (i % 3)

/-- The stage after an epoch. -/
def Stage.next (S : Stage) (E : Epoch S) : Stage where
  Ω := S.Ω × Fin E.K
  fin := inferInstance
  dec := inferInstance
  ne := ⟨(Classical.arbitrary _, ⟨0, E.hK⟩)⟩
  B := S.B + E.K
  r t x := if t < S.D then S.r t x.1 else E.move (t - S.D) x.1 x.2
  p t x := if t < S.D then S.p t x.1 else some (E.pos (t - S.D) x.1 x.2)
  abs x := S.abs x.1 || decide ((x.2 : ℕ) < E.a)
  s x := S.s x.1
  u x := S.u x.1
  flip x := (S.flip x.1, x.2)

theorem tri_eq (b : ℕ) (j : Fin 4) (e : ℕ) (he : e < 3) : tri (12 * b + 3 * j + e) = j := by
  apply Fin.ext
  simp only [tri, Fin.ofNat]
  omega

theorem pat_zero (e : ℕ) : pat 0 e = true := by simp [pat]

/-- Needed to read the label off the past in Claim F. -/
theorem Epoch.move_middle (E : Epoch S) (b : ℕ) (ω : S.Ω) (y : ℕ) (h : S.abs ω = false) :
    E.move (12 * b + 3 * (-S.u ω : Fin 4) + 1) ω y =
      if y = b then !E.W b (-S.u ω) ω else E.W b (-S.u ω) ω := by
  have h1 : (12 * b + 3 * ((-S.u ω : Fin 4) : ℕ) + 1) / 12 = b := by omega
  have h2 : (12 * b + 3 * ((-S.u ω : Fin 4) : ℕ) + 1) % 3 = 1 := by omega
  have h3 : S.u ω + -S.u ω = 0 := by generalize S.u ω = v; revert v; decide
  rw [Epoch.move, h, h1, h2, tri_eq b _ 1 (by omega), Epoch.real, h3]
  simp only [Bool.false_eq_true, ite_false, true_and]
  split_ifs with hy
  · cases E.W b (-S.u ω) ω <;> simp [pat]
  · rw [Epoch.pred, h3, ite_eq_right (by simp), pat_zero]; simp

theorem Epoch.label_iff (E : Epoch S) (b : ℕ) (ω : S.Ω) (y y' : ℕ) (h : S.abs ω = false)
    (he : E.move (12 * b + 3 * (-S.u ω : Fin 4) + 1) ω y =
      E.move (12 * b + 3 * (-S.u ω : Fin 4) + 1) ω y') : y = b ↔ y' = b := by
  rw [E.move_middle b ω y h, E.move_middle b ω y' h] at he
  revert he
  by_cases h1 : y = b <;> by_cases h2 : y' = b <;> cases E.W b (-S.u ω) ω <;> simp [h1, h2]

theorem Stage.next_D (S : Stage) (E : Epoch S) : (S.next E).D = S.D + 12 * E.K := by
  simp only [Stage.D, Stage.next]; ring

theorem Stage.next_r_old (S : Stage) (E : Epoch S) {t : ℕ} (ht : t < S.D) (x : (S.next E).Ω) :
    (S.next E).r t x = S.r t x.1 := by simp only [Stage.next, ht, ite_true]

theorem Stage.next_p_old (S : Stage) (E : Epoch S) {t : ℕ} (ht : t < S.D) (x : (S.next E).Ω) :
    (S.next E).p t x = S.p t x.1 := by simp only [Stage.next, ht, ite_true]

theorem Stage.next_r_new (S : Stage) (E : Epoch S) (i : ℕ) (x : (S.next E).Ω) :
    (S.next E).r (S.D + i) x = E.move i x.1 x.2 := by
  simp only [Stage.next, Nat.not_lt.2 (Nat.le_add_right _ _), ite_false, Nat.add_sub_cancel_left]

theorem Stage.next_p_new (S : Stage) (E : Epoch S) (i : ℕ) (x : (S.next E).Ω) :
    (S.next E).p (S.D + i) x = some (E.pos i x.1 x.2) := by
  simp only [Stage.next, Nat.not_lt.2 (Nat.le_add_right _ _), ite_false, Nat.add_sub_cancel_left]

/-- The place of the mistake in Claim F and in Step 8 of the written proof. -/
theorem Epoch.pos_ne_move (E : Epoch S) {i : ℕ} {ω : S.Ω} {y : ℕ} (h : E.pos i ω y ≠ E.move i ω y) :
    S.abs ω = false ∧ i = 12 * y + 3 * (-S.u ω : Fin 4) + 1 := by
  unfold Epoch.pos Epoch.move at h
  by_cases ha : S.abs ω = true
  · simp [ha] at h
  · refine ⟨by simpa using ha, ?_⟩
    rw [ite_eq_right ha, ite_eq_right ha] at h
    unfold Epoch.real at h
    by_cases hr : S.u ω + tri i = 0 ∧ y = i / 12
    · rw [ite_eq_left hr] at h
      have hp : E.pred (i / 12) (tri i) ω y = 0 := by
        rw [Epoch.pred, hr.1, ite_eq_right (by simp)]
      rw [hp, pat_zero] at h
      have he : i % 3 = 1 := by
        by_contra hne
        have : pat 2 (i % 3) = true := by
          simp only [pat, Bool.not_eq_true', decide_eq_false_iff_not]
          intro h'
          have h'' : (2 : ℕ) = i % 3 + 1 := h'
          omega
        rw [this] at h
        exact h rfl
      have ht : -S.u ω = tri i := by
        have := hr.1
        revert this
        generalize S.u ω = v
        generalize tri i = v'
        revert v v'; decide
      rw [ht, hr.2]
      simp only [tri, Fin.ofNat]
      omega
    · rw [ite_eq_right hr] at h
      exact absurd rfl h

theorem Stage.next_triple (S : Stage) (E : Epoch S) (x : (S.next E).Ω) (k : ℕ) :
    (∀ e < 3, (S.next E).p (S.D + (3 * k + e)) x = some ((S.next E).r (S.D + (3 * k + e)) x)) ∨
    ((S.next E).p (S.D + (3 * k + 0)) x = some ((S.next E).r (S.D + (3 * k + 0)) x) ∧
      (S.next E).r (S.D + (3 * k + 1)) x = (!(S.next E).r (S.D + (3 * k + 0)) x) ∧
      (S.next E).p (S.D + (3 * k + 1)) x = some ((S.next E).r (S.D + (3 * k + 0)) x) ∧
      (S.next E).r (S.D + (3 * k + 2)) x = (S.next E).r (S.D + (3 * k + 0)) x ∧
      (S.next E).p (S.D + (3 * k + 2)) x = some ((S.next E).r (S.D + (3 * k + 0)) x)) := by
  simp only [Stage.next_r_new, Stage.next_p_new]
  obtain ⟨ω, y⟩ := x
  simp only
  by_cases h : ∀ e < 3, E.pos (3 * k + e) ω y = E.move (3 * k + e) ω y
  · exact Or.inl fun e he => by rw [h e he]
  · right
    push Not at h
    obtain ⟨e, he, hne⟩ := h
    obtain ⟨ha, hi⟩ := E.pos_ne_move hne
    set j : Fin 4 := -S.u ω with hj
    have he1 : e = 1 := by omega
    subst he1
    have hk : 3 * k = 12 * (y : ℕ) + 3 * (j : ℕ) := by omega
    have h3 : S.u ω + j = 0 := by rw [hj]; generalize S.u ω = v; revert v; decide
    have key : ∀ e < 3, E.move (3 * k + e) ω y = (E.W y j ω == pat 2 e) ∧
        E.pos (3 * k + e) ω y = E.W y j ω := fun e he => by
      have h1 : (12 * (y : ℕ) + 3 * (j : ℕ) + e) / 12 = y := by omega
      have h2 : (12 * (y : ℕ) + 3 * (j : ℕ) + e) % 3 = e := by omega
      rw [hk, Epoch.move, Epoch.pos, ha, h1, h2, tri_eq _ j e he, Epoch.real, Epoch.pred, h3]
      simp [pat_zero]
    rw [(key 0 (by omega)).1, (key 0 (by omega)).2, (key 1 (by omega)).1, (key 1 (by omega)).2,
      (key 2 (by omega)).1, (key 2 (by omega)).2]
    cases E.W y j ω <;> simp [pat]

theorem Stage.Good.next {S : Stage} (H : S.Good) (E : Epoch S) : (S.next E).Good where
  path x := by
    have H0 := H.path x.1
    refine ⟨fun i hi => ?_, fun i h1 h2 => ?_, ?_, fun k hk => ?_⟩
    · rw [S.next_p_old E (by simp only [Stage.D]; omega)]; exact H0.seed i hi
    · rw [S.next_p_old E (by simp only [Stage.D]; omega), S.next_r_old E (by simp only [Stage.D]; omega)]
      exact H0.warm i h1 h2
    · refine le_trans H0.repeats (le_of_eq ?_)
      congr 1
      refine filter_congr fun j hj => ?_
      rw [mem_range] at hj
      rw [S.next_r_old E (by simp only [Stage.D]; omega), S.next_r_old E (by simp only [Stage.D]; omega)]
    · change k < 4 * (S.B + E.K) at hk
      by_cases hk' : k < 4 * S.B
      · have h := H0.triple k hk'
        have hD : 20 + 3 * k + 2 < S.D := by simp only [Stage.D]; omega
        rcases h with h | h
        · left
          intro e he
          rw [S.next_p_old E (by omega), S.next_r_old E (by omega)]
          exact h e he
        · right
          rw [S.next_p_old E (by omega), S.next_r_old E (by omega), S.next_p_old E (by omega),
            S.next_r_old E (by omega), S.next_p_old E (by omega), S.next_r_old E (by omega)]
          exact h
      · have h := S.next_triple E x (k - 4 * S.B)
        have he : ∀ e, S.D + (3 * (k - 4 * S.B) + e) = 20 + 3 * k + e := fun e => by
          simp only [Stage.D]; omega
        simp only [he] at h
        exact h
  causal t ht x x' h := by
    by_cases htD : t < S.D
    · rw [S.next_p_old E htD, S.next_p_old E htD]
      refine H.causal t htD _ _ fun i hi => ?_
      have := h i hi
      rwa [S.next_r_old E (hi.trans htD), S.next_r_old E (hi.trans htD)] at this
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 htD)
      rw [S.next_p_new, S.next_p_new]
      obtain ⟨ω, y⟩ := x
      obtain ⟨ω', y'⟩ := x'
      have hk := H.known ω ω' fun i hi =>
        (S.next_r_old E hi (ω, y)).symm.trans ((h i (by omega)).trans (S.next_r_old E hi (ω', y')))
      simp only
      congr 1
      by_cases ha : S.abs ω = true
      · rw [Epoch.pos, Epoch.pos, ← hk.2.1, ha, ← hk.1]; simp
      · have ha : S.abs ω = false := by simpa using ha
        obtain rfl := hk.2.2 ha
        have hrep : E.repair (i / 12) ω y = E.repair (i / 12) ω y' := by
          unfold Epoch.repair
          by_cases hb : i / 12 = 0
          · simp [hb]
          · have hlt : 12 * (i / 12 - 1) + 3 * ((-S.u ω : Fin 4) : ℕ) + 1 < i := by omega
            have h1 := (S.next_r_new E _ (ω, y)).symm.trans
              ((h (S.D + (12 * (i / 12 - 1) + 3 * ((-S.u ω : Fin 4) : ℕ) + 1)) (by omega)).trans
                (S.next_r_new E _ (ω, y')))
            have h2 := E.label_iff _ ω y y' ha h1
            have h3 : ((y : ℕ) + 1 = i / 12) ↔ ((y' : ℕ) + 1 = i / 12) := by omega
            simp [hb, h3]
        rw [Epoch.pos, Epoch.pos, Epoch.pred, Epoch.pred, hrep]
  known x x' h := by
    obtain ⟨ω, y⟩ := x
    obtain ⟨ω', y'⟩ := x'
    have hk := H.known ω ω' fun i hi =>
      (S.next_r_old E hi (ω, y)).symm.trans
        ((h i (by rw [S.next_D]; omega)).trans (S.next_r_old E hi (ω', y')))
    by_cases ha : S.abs ω = true
    · refine ⟨hk.1, ?_, fun h' => ?_⟩
      · simp only [Stage.next]; rw [← hk.2.1, ha]; simp
      · simp only [Stage.next, ha, Bool.true_or, Bool.true_eq_false] at h'
    · have ha : S.abs ω = false := by simpa using ha
      obtain rfl := hk.2.2 ha
      have hy : y = y' := by
        have h1 := (S.next_r_new E _ (ω, y)).symm.trans
          ((h (S.D + (12 * (y : ℕ) + 3 * ((-S.u ω : Fin 4) : ℕ) + 1))
            (by rw [S.next_D]; have := y.2; omega)).trans (S.next_r_new E _ (ω, y')))
        exact (Fin.ext ((E.label_iff _ ω y y' ha h1).1 rfl)).symm
      subst hy
      exact ⟨rfl, rfl, fun _ => rfl⟩
  flip_flip x := Prod.ext (H.flip_flip x.1) rfl
  u_flip x := by simp only [Stage.next, H.u_flip]
  abs_flip x := by simp only [Stage.next, H.abs_flip]
  s_flip x := by simp only [Stage.next, H.s_flip]

/-- The number of wrong predictions before the date `n` within the dates of the stage. -/
def Stage.mis (S : Stage) (n : ℕ) (ω : S.Ω) : ℕ :=
  misses (fun t => S.r t ω) (fun t => S.p t ω) (min n S.D)

theorem Stage.next_mis (S : Stage) (E : Epoch S) (n : ℕ) (x : (S.next E).Ω) :
    (S.next E).mis n x ≤ S.mis n x.1 + if S.D < n ∧ S.abs x.1 = false then 1 else 0 := by
  classical
  have hsub : ((range (min n (S.next E).D)).filter fun i => 8 ≤ i ∧
      (S.next E).p i x ≠ some ((S.next E).r i x)) ⊆
      ((range (min n S.D)).filter fun i => 8 ≤ i ∧ S.p i x.1 ≠ some (S.r i x.1)) ∪
      if S.D < n ∧ S.abs x.1 = false then
        {S.D + (12 * (x.2 : ℕ) + 3 * ((-S.u x.1 : Fin 4) : ℕ) + 1)} else ∅ := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    obtain ⟨hin, h8, hne⟩ := hi
    rw [mem_union]
    by_cases hiD : i < S.D
    · left
      rw [S.next_p_old E hiD, S.next_r_old E hiD] at hne
      rw [mem_filter, mem_range]
      exact ⟨by omega, h8, hne⟩
    · right
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 hiD)
      rw [S.next_p_new, S.next_r_new] at hne
      obtain ⟨ha, hk⟩ := E.pos_ne_move fun h => hne (by rw [h])
      rw [ite_eq_left ⟨by omega, ha⟩, mem_singleton, hk]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add le_rfl ?_
  split_ifs <;> simp

/-- The stage `S'` arises from `S` by an epoch with `K` blocks, up to the names of the outcomes. -/
def Extends (S S' : Stage) (K : ℕ) : Prop :=
  ∃ e : S'.Ω ≃ S.Ω × Fin K, S'.B = S.B + K ∧
    (∀ t < S.D, ∀ ω, S'.r t ω = S.r t (e ω).1) ∧ (∀ t < S.D, ∀ ω, S'.p t ω = S.p t (e ω).1) ∧
    ∀ n ω, S'.mis n ω ≤ S.mis n (e ω).1 + if S.D < n ∧ S.abs (e ω).1 = false then 1 else 0

theorem Stage.extends_next (S : Stage) (E : Epoch S) : Extends S (S.next E) E.K :=
  ⟨Equiv.refl _, rfl, fun _ ht x => S.next_r_old E ht x, fun _ ht x => S.next_p_old E ht x,
    fun n x => S.next_mis E n x⟩

/-- The means are 0 and the pair correlations are at most `ρ` in absolute value, under the uniform law of the
stage. -/
def Stage.Fair (ρ : ℝ) (S : Stage) : Prop :=
  (∀ t < S.D, ∑ ω, sign (S.r t ω) = 0) ∧
    ∀ t t' : ℕ, t < t' → t' < S.D → |∑ ω, sign (S.r t ω) * sign (S.r t' ω)| ≤ ρ * Fintype.card S.Ω

end PairwiseFairSolventTradingGapSynthesis
