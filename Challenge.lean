/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # The trading gap for moves whose pairs look fair up to a tolerance

A trader knows the law of `T` up/down moves `r_1, …, r_T = ±1` and holds a position in `[-1, 1]` at each date,
chosen from the earlier moves. Trading costs `c` per unit traded. Under a `ρ`-fair law every move has mean 0 and
any two moves satisfy `|E r_s r_t| ≤ ρ`. The least expected shortfall from the trader who foresees every move
is determined up to an additive 19, for all `T ≥ 2`, `ρ ∈ [0, 1]` and `c ∈ [0, 1/2]`. This file holds the
definitions and the statements. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open MeasureTheory Filter

/-! ## Signs, rules and gains -/

/-- The move coded by a bit: `+1` for `true` and `-1` for `false`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The move `r_t` of the date `t` on the observed prefix `x = [r_1, …, r_n]`, for `1 ≤ t ≤ n`. The value
is 0 for `t = 0` and for `t > n`. The value at `t = 0` is the starting position of the clairvoyant
trader. The values for `t > n` are never used below. -/
def move (x : List Bool) (t : ℕ) : ℝ := if t = 0 then 0 else (x[t - 1]?).elim 0 sign

/-- A trading rule gives a position in `[-1, 1]` for every finite list of observed moves. The position held
at the date `t ≥ 1` is the value at the list `[r_1, …, r_{t-1}]`, so it depends on the earlier moves only.
A rule may be chosen from the law of the moves. -/
abbrev Rule : Type := List Bool → Set.Icc (-1 : ℝ) 1

/-- The position `θ_t` of the rule `θ` at the date `t` on the observed prefix `x`, with `θ_0 = 0`. For
`1 ≤ t ≤ x.length + 1` it is the value of the rule at the first `t - 1` moves of `x`. -/
def position (θ : Rule) (x : List Bool) (t : ℕ) : ℝ := if t = 0 then 0 else (θ (x.take (t - 1)) : ℝ)

/-- The net gain `∑_{t=1}^n v_t r_t - c (∑_{t=1}^n |v_t - v_{t-1}| + |v_n|)` of the positions `v` against
the moves `r`, if they are liquidated at the date `n`. The trading cost is `c` per unit traded. In all uses
below `v_0 = 0`. -/
def netGain (c : ℝ) (v r : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 n, v t * r t - c * (∑ t ∈ Finset.Icc 1 n, |v t - v (t - 1)| + |v n|)

/-- The net gain `P_n(θ)` of the rule `θ`, liquidated at `n`, on the prefix `x` of length `n`. -/
def ruleGain (c : ℝ) (θ : Rule) (x : List Bool) : ℝ := netGain c (position θ x) (move x) x.length

/-- The clairvoyant sign benchmark `Q_n = P_n(r)` on the prefix `x` of length `n`: the position at each date
`1 ≤ t ≤ n` is the move `r_t` itself, and the starting position is 0. -/
def clairvoyantGain (c : ℝ) (x : List Bool) : ℝ := netGain c (move x) (move x) x.length

/-- The gap `Q_n - P_n(θ)` on the prefix `x` of length `n`. -/
def tradingGap (c : ℝ) (θ : Rule) (x : List Bool) : ℝ := clairvoyantGain c x - ruleGain c θ x

/-! ## Laws of the moves

A law of length `T` is a measure on `Fin T → Bool`, and an infinite law is a measure on `ℕ → Bool`. In both
cases the coordinate `i = 0, 1, 2, …` is the move of the date `i + 1`. -/

/-- `P` is a probability law under which any two moves at different dates satisfy `|E r_s r_t| ≤ ρ`. The means
may be different from 0. -/
structure PairsWithin {ι : Type} [LT ι] (ρ : ℝ) (P : Measure (ι → Bool)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  pair : ∀ s t : ι, s < t → |∫ ω, sign (ω s) * sign (ω t) ∂P| ≤ ρ

/-- `P` is a `ρ`-fair law: a probability law with `E r_t = 0` at every date and `|E r_s r_t| ≤ ρ` for any two
different dates. -/
structure IsFairLaw {ι : Type} [LT ι] (ρ : ℝ) (P : Measure (ι → Bool)) : Prop where
  pairsWithin : PairsWithin ρ P
  mean : ∀ t : ι, ∫ ω, sign (ω t) ∂P = 0

/-- The law of the first `T` moves under an infinite law. -/
noncomputable def firstMoves (T : ℕ) (P : Measure (ℕ → Bool)) : Measure (Fin T → Bool) :=
  P.map fun ω i => ω i

/-- The list `x` is a prefix of positive probability: the moves begin with `x` with positive probability under
the law `P` of length `T`. This is impossible if `x` is longer than `T`. -/
def IsSupported {T : ℕ} (P : Measure (Fin T → Bool)) (x : List Bool) : Prop :=
  0 < P {ω | x <+: List.ofFn ω}

/-- The rule `θ` is solvent up to `T` at the cost `c` under the law `P` of length `T`: `P_n(θ) ≥ 0` on every
prefix of positive probability, for every length `n ≤ T`. -/
def IsSolvent {T : ℕ} (c : ℝ) (θ : Rule) (P : Measure (Fin T → Bool)) : Prop :=
  ∀ x : List Bool, IsSupported P x → 0 ≤ ruleGain c θ x

/-- The expected gap `E[Q_T - P_T(θ)]` under the law `P` of length `T`. The sample space is finite, so for a
probability law this is a finite sum. -/
noncomputable def expectedGap {T : ℕ} (c : ℝ) (θ : Rule) (P : Measure (Fin T → Bool)) : ℝ :=
  ∫ ω, tradingGap c θ (List.ofFn ω) ∂P

/-- All expected gaps of a `ρ`-fair law of length `T` and a rule that is solvent up to `T` at the cost `c`. -/
def solventGaps (c : ℝ) (T : ℕ) (ρ : ℝ) : Set ℝ :=
  {g | ∃ (P : Measure (Fin T → Bool)) (θ : Rule),
    IsFairLaw ρ P ∧ IsSolvent c θ P ∧ g = expectedGap c θ P}

/-- All expected gaps of a `ρ`-fair law of length `T` and a rule, solvent or not. -/
def allGaps (c : ℝ) (T : ℕ) (ρ : ℝ) : Set ℝ :=
  {g | ∃ (P : Measure (Fin T → Bool)) (θ : Rule), IsFairLaw ρ P ∧ g = expectedGap c θ P}

/-- The least expected gap `D_c(T; ρ)`: the infimum over all `ρ`-fair laws of length `T` and all rules that are
solvent up to `T`. By `leastGap_isGLB` it is a true infimum for `ρ ≥ 0` and `0 ≤ c ≤ 1/2`. -/
noncomputable def leastGap (c : ℝ) (T : ℕ) (ρ : ℝ) : ℝ := sInf (solventGaps c T ρ)

/-- The number `D°_c(T; ρ)`: the same infimum without the solvency requirement. -/
noncomputable def leastGapWithoutSolvency (c : ℝ) (T : ℕ) (ρ : ℝ) : ℝ := sInf (allGaps c T ρ)

/-! ## The rate function -/

/-- The iterated logarithm `log* x`: the least `k ≥ 0` such that applying `log₂` to `x` `k` times gives a
number `≤ 1`. By `logStar_spec` such a `k` exists for every real `x`. -/
noncomputable def logStar (x : ℝ) : ℕ := sInf {k : ℕ | (Real.logb 2)^[k] x ≤ 1}

/-- `ℓ(x) = log₂ log₂ max(x, 2)`. -/
noncomputable def logLog (x : ℝ) : ℝ := Real.logb 2 (Real.logb 2 (max x 2))

/-- The number `min(T, 1/ρ)`, where `1/0 = ∞`. So it is `T` for `ρ = 0`. -/
noncomputable def pairHorizon (T : ℕ) (ρ : ℝ) : ℝ := if ρ = 0 then (T : ℝ) else min (T : ℝ) (1 / ρ)

/-- `Δ(T, ρ) = max(0, log* T - log*(1/ρ))` for `ρ ≠ 0`, and `Δ(T, 0) = 0`. The difference is taken in the real
numbers. -/
noncomputable def starExcess (T : ℕ) (ρ : ℝ) : ℝ :=
  if ρ = 0 then 0 else max 0 ((logStar T : ℝ) - logStar (1 / ρ))

/-- The rate function `Λ(T, ρ) = ℓ(min(T, 1/ρ)) + (1 - ρ) Δ(T, ρ)`. -/
noncomputable def rate (T : ℕ) (ρ : ℝ) : ℝ := logLog (pairHorizon T ρ) + (1 - ρ) * starExcess T ρ

/-! ## The definitions are meaningful -/

/-- For every real `x` some iterate of `log₂` at `x` is `≤ 1`, and `logStar x` is the least number of steps. It
is 0 for `x ≤ 1`, and `log* 2 = 1`, `log* 4 = 2`, `log* 16 = 3`, `log* 65536 = 4`. -/
theorem logStar_spec :
    (∀ x : ℝ, (Real.logb 2)^[logStar x] x ≤ 1 ∧ ∀ k : ℕ, (Real.logb 2)^[k] x ≤ 1 → logStar x ≤ k) ∧
    (∀ x : ℝ, x ≤ 1 → logStar x = 0) ∧
    logStar 2 = 1 ∧ logStar 4 = 2 ∧ logStar 16 = 3 ∧ logStar 65536 = 4 := by
  sorry

/-- For `ρ ≥ 0`, `0 ≤ c ≤ 1/2` and every length `T`, both numbers are greatest lower bounds of the expected
gaps they range over. So these sets are not empty and are bounded below. Moreover
`0 ≤ D°_c(T; ρ) ≤ D_c(T; ρ)`. -/
theorem leastGap_isGLB (T : ℕ) (ρ c : ℝ) (hρ : 0 ≤ ρ) (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsGLB (solventGaps c T ρ) (leastGap c T ρ) ∧
    IsGLB (allGaps c T ρ) (leastGapWithoutSolvency c T ρ) ∧
    0 ≤ leastGapWithoutSolvency c T ρ ∧
    leastGapWithoutSolvency c T ρ ≤ leastGap c T ρ := by
  sorry

/-! ## The crossover -/

/-- **Main theorem.** For all integers `T ≥ 2`, all `ρ` in `[0, 1]` and all `c` in `[0, 1/2]`, the least
expected gap `D_c(T; ρ)` differs from `2(1 - 2c) Λ(T, ρ)` by at most 19. -/
theorem near_fair_crossover (T : ℕ) (hT : 2 ≤ T) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |leastGap c T ρ - 2 * (1 - 2 * c) * rate T ρ| ≤ 19 := by
  sorry

/-- **Lower bound without solvency.** Let `T ≥ 2`, `ρ ∈ [0, 1]` and `c ∈ [0, 1/2]`. For every probability law of
length `T` with `|E r_s r_t| ≤ ρ` for all `s < t`, even with means different from 0, and for every rule, solvent
or not, the expected gap is at least `2(1 - 2c)(Λ(T, ρ) - 9.4)`. So `D°_c(T; ρ)` has the same lower bound. -/
theorem lower_bound (T : ℕ) (hT : 2 ≤ T) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (∀ P : Measure (Fin T → Bool), PairsWithin ρ P → ∀ θ : Rule,
      2 * (1 - 2 * c) * (rate T ρ - 9.4) ≤ expectedGap c θ P) ∧
    2 * (1 - 2 * c) * (rate T ρ - 9.4) ≤ leastGapWithoutSolvency c T ρ := by
  sorry

/-- **Upper bound by one law and one rule.** For each `ρ ∈ [0, 1]` there are one infinite `ρ`-fair law `P` and
one rule `θ`, chosen before the cost and the horizon, such that for every `c ∈ [0, 1/2]`:
1. `P_n(θ) ≥ 0` on every prefix of positive probability, and `P_n(θ) ≥ 3` there if `n ≥ 20`;
2. for every `T ≥ 2`, the gap `Q_T - P_T(θ)` is at most `2(1 - 2c)(ℓ(min(T, 1/ρ)) + Δ(T, ρ)) + 17` on every
   prefix of length `T` of positive probability;
3. for every `T ≥ 2`, the expected gap `E[Q_T - P_T(θ)]` is at most `2(1 - 2c) Λ(T, ρ) + 19`. -/
theorem upper_bound (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (P : Measure (ℕ → Bool)) (θ : Rule), IsFairLaw ρ P ∧ ∀ c ∈ Set.Icc (0 : ℝ) (1 / 2),
      (∀ x : List Bool, IsSupported (firstMoves x.length P) x →
        0 ≤ ruleGain c θ x ∧ (20 ≤ x.length → 3 ≤ ruleGain c θ x)) ∧
      (∀ T : ℕ, 2 ≤ T → ∀ x : List Bool, x.length = T → IsSupported (firstMoves T P) x →
        tradingGap c θ x ≤ 2 * (1 - 2 * c) * (logLog (pairHorizon T ρ) + starExcess T ρ) + 17) ∧
      ∀ T : ℕ, 2 ≤ T → expectedGap c θ (firstMoves T P) ≤ 2 * (1 - 2 * c) * rate T ρ + 19 := by
  sorry

/-! ## Corollaries -/

/-- **Any fixed tolerance replaces `log log` by `log*`.** For each `ρ ∈ (0, 1]` there is a constant `C`, which
depends on `ρ` only, such that `D_c(T; ρ)` differs from `2(1 - 2c)(1 - ρ) log* T` by at most `C` for all
integers `T ≥ 2` and all `c ∈ [0, 1/2]`. -/
theorem fixed_tolerance (ρ : ℝ) (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∀ c ∈ Set.Icc (0 : ℝ) (1 / 2),
      |leastGap c T ρ - 2 * (1 - 2 * c) * (1 - ρ) * logStar T| ≤ C := by
  sorry

/-- **How much fairness the `log log` law needs.** Fix `c ∈ [0, 1/2)` and tolerances `ρ_T ∈ [0, 1]`. Then
`D_c(T; ρ_T) = 2(1 - 2c) log₂ log₂ T + O(1)` as `T → ∞` if and only if there is `δ > 0` with `ρ_T ≤ T^(-δ)` for
all sufficiently large `T`. -/
theorem logLog_law_iff (c : ℝ) (hc : c ∈ Set.Ico (0 : ℝ) (1 / 2)) (ρ : ℕ → ℝ)
    (hρ : ∀ T, ρ T ∈ Set.Icc (0 : ℝ) 1) :
    (∃ C : ℝ, ∀ᶠ T : ℕ in atTop,
      |leastGap c T (ρ T) - 2 * (1 - 2 * c) * Real.logb 2 (Real.logb 2 T)| ≤ C) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℕ in atTop, ρ T ≤ (T : ℝ) ^ (-δ) := by
  sorry

/-- **The exact case.** If all pairs are uncorrelated, that is for `ρ = 0`, the least expected gap differs from
`2(1 - 2c) log₂ log₂ T` by at most 19, for all integers `T ≥ 2` and all `c ∈ [0, 1/2]`. -/
theorem exact_case (T : ℕ) (hT : 2 ≤ T) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |leastGap c T 0 - 2 * (1 - 2 * c) * Real.logb 2 (Real.logb 2 T)| ≤ 19 := by
  sorry

end PairwiseFairSolventTradingGapSynthesis
