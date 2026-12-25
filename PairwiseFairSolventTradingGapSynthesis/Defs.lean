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

/-! # Definitions

Moves, trading rules, net gains, `ρ`-fair laws, the least expected gap and the rate function. -/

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

end PairwiseFairSolventTradingGapSynthesis
