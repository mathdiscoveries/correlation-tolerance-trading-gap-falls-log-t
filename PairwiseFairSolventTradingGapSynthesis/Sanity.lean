/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import PairwiseFairSolventTradingGapSynthesis.LogStar
public import PairwiseFairSolventTradingGapSynthesis.Main
public import PairwiseFairSolventTradingGapSynthesis.Corollaries

/-! # Sanity checks

1. For every statement in `Challenge.lean`, a witness that its variables and hypotheses can be satisfied
   together.
2. For every definition, tests that hold and tests that fail.

The examples use three laws: every move is up, all moves are equal to one fair move, and two independent fair
moves. The main rule is `follow`, which repeats the last move. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis.Sanity

open PairwiseFairSolventTradingGapSynthesis MeasureTheory Filter
open scoped ENNReal

/-! ## Example laws and rules -/

/-- The fair mixture of two laws. -/
noncomputable def coinMix {ι : Type} (P Q : Measure (ι → Bool)) : Measure (ι → Bool) :=
  (2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q

/-- The law under which every move is up. -/
noncomputable def allUp (ι : Type) : Measure (ι → Bool) := Measure.dirac fun _ => true

/-- The law under which all moves are equal to one fair move. -/
noncomputable def oneCoin (ι : Type) : Measure (ι → Bool) :=
  coinMix (Measure.dirac fun _ => true) (Measure.dirac fun _ => false)

/-- The law of two independent fair moves. -/
noncomputable def twoCoins : Measure (Fin 2 → Bool) :=
  coinMix (oneCoin (Fin 2)) (coinMix (Measure.dirac ![true, false]) (Measure.dirac ![false, true]))

/-- The rule that starts flat and then repeats the last move. -/
def follow : Rule := fun x =>
  if x = [] then ⟨0, by norm_num⟩ else
    if x.getLast? = some true then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩

/-- The rule that never trades. -/
def flat : Rule := fun _ => ⟨0, by norm_num⟩

private instance coinMix_prob {ι : Type} (P Q : Measure (ι → Bool)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (coinMix P Q) :=
  ⟨by simp [coinMix, ENNReal.inv_two_add_inv_two]⟩

private instance oneCoin_prob (ι : Type) : IsProbabilityMeasure (oneCoin ι) := by
  unfold oneCoin; infer_instance

private instance allUp_prob (ι : Type) : IsProbabilityMeasure (allUp ι) := by
  unfold allUp; infer_instance

private instance twoCoins_prob : IsProbabilityMeasure twoCoins := by
  unfold twoCoins; infer_instance

private theorem integral_coinMix {ι : Type} {P Q : Measure (ι → Bool)} {f : (ι → Bool) → ℝ}
    (hP : Integrable f P) (hQ : Integrable f Q) :
    ∫ ω, f ω ∂coinMix P Q = (∫ ω, f ω ∂P + ∫ ω, f ω ∂Q) / 2 := by
  rw [coinMix, integral_add_measure (hP.smul_measure (by simp)) (hQ.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure]
  simp; ring

private theorem measurable_sign : Measurable sign := measurable_of_countable _

private theorem measurable_one {ι : Type} (t : ι) : Measurable fun ω : ι → Bool => sign (ω t) :=
  measurable_sign.comp (measurable_pi_apply t)

private theorem measurable_two {ι : Type} (s t : ι) :
    Measurable fun ω : ι → Bool => sign (ω s) * sign (ω t) :=
  (measurable_one s).mul (measurable_one t)

private theorem integral_oneCoin {ι : Type} {f : (ι → Bool) → ℝ} (hf : Measurable f) :
    ∫ ω, f ω ∂oneCoin ι = (f (fun _ => true) + f fun _ => false) / 2 := by
  rw [oneCoin, integral_coinMix, integral_dirac' _ _ hf.stronglyMeasurable,
    integral_dirac' _ _ hf.stronglyMeasurable]
  · exact (integrable_dirac' hf.stronglyMeasurable (by simp))
  · exact (integrable_dirac' hf.stronglyMeasurable (by simp))

private theorem integral_twoCoins (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω, f ω ∂twoCoins =
      ((f (fun _ => true) + f fun _ => false) / 2 + (f ![true, false] + f ![false, true]) / 2) / 2 := by
  have hf : Measurable f := measurable_of_countable f
  rw [twoCoins, integral_coinMix Integrable.of_finite Integrable.of_finite, integral_oneCoin hf,
    integral_coinMix Integrable.of_finite Integrable.of_finite, integral_dirac, integral_dirac]

private theorem oneCoin_fair {ι : Type} [LT ι] : IsFairLaw 1 (oneCoin ι) where
  pairsWithin := ⟨inferInstance, fun s t _ => by
    rw [integral_oneCoin (measurable_two s t)]
    norm_num [sign]⟩
  mean t := by
    rw [integral_oneCoin (measurable_one t)]; norm_num [sign]

private theorem oneCoin_fair_single : IsFairLaw 0 (oneCoin (Fin 1)) where
  pairsWithin := ⟨inferInstance, fun s t h => by omega⟩
  mean := oneCoin_fair.mean

private theorem twoCoins_fair : IsFairLaw 0 twoCoins where
  pairsWithin := ⟨inferInstance, fun s t h => by
    have hs : s = 0 := by omega
    have ht : t = 1 := by omega
    subst hs ht
    rw [integral_twoCoins]; norm_num [sign]⟩
  mean t := by
    rw [integral_twoCoins]; fin_cases t <;> norm_num [sign]

private theorem allUp_pairs {ι : Type} [LT ι] : PairsWithin 1 (allUp ι) :=
  ⟨inferInstance, fun s t _ => by
    rw [allUp, integral_dirac' _ _ (measurable_two s t).stronglyMeasurable]
    norm_num [sign]⟩

private theorem gain_nil (c : ℝ) (θ : Rule) : ruleGain c θ [] = 0 := by
  simp [ruleGain, netGain, position]

private theorem flat_solvent {T : ℕ} (c : ℝ) (P : Measure (Fin T → Bool)) : IsSolvent c flat P :=
  fun x _ => by simp [ruleGain, netGain, position, flat]

/-! ## Witnesses for the hypotheses -/

theorem logStar_spec_nonvacuous : ∃ x : ℝ, 1 < x ∧ logStar x = 3 :=
  ⟨16, by norm_num, logStar_spec.2.2.2.2.1⟩

theorem leastGap_isGLB_nonvacuous :
    ∃ (_T : ℕ) (ρ c : ℝ), ∃ _ : 0 ≤ ρ, ∃ _ : c ∈ Set.Icc (0 : ℝ) (1 / 2), True :=
  ⟨5, 1 / 3, 1 / 4, by norm_num, by norm_num, trivial⟩

theorem near_fair_crossover_nonvacuous :
    ∃ (T : ℕ), ∃ _ : 2 ≤ T, ∃ (ρ : ℝ), ∃ _ : ρ ∈ Set.Icc (0 : ℝ) 1, ∃ (c : ℝ),
      ∃ _ : c ∈ Set.Icc (0 : ℝ) (1 / 2), True :=
  ⟨5, by norm_num, 1 / 3, by norm_num, 1 / 4, by norm_num, trivial⟩

theorem lower_bound_nonvacuous :
    ∃ (T : ℕ), ∃ _ : 2 ≤ T, ∃ (ρ : ℝ), ∃ _ : ρ ∈ Set.Icc (0 : ℝ) 1, ∃ (c : ℝ),
      ∃ _ : c ∈ Set.Icc (0 : ℝ) (1 / 2), True :=
  ⟨5, by norm_num, 1 / 3, by norm_num, 1 / 4, by norm_num, trivial⟩

/-- The laws in `lower_bound` exist for `T = 2`: one at the tolerance 0, and one at the tolerance 1 whose
means are different from 0. -/
theorem lower_bound_law_nonvacuous :
    PairsWithin 0 twoCoins ∧ PairsWithin 1 (allUp (Fin 2)) ∧ ∫ ω, sign (ω 0) ∂allUp (Fin 2) ≠ 0 :=
  ⟨twoCoins_fair.pairsWithin, allUp_pairs, by rw [allUp, integral_dirac]; norm_num [sign]⟩

theorem upper_bound_nonvacuous : ∃ (ρ : ℝ), ∃ _ : ρ ∈ Set.Icc (0 : ℝ) 1, True :=
  ⟨1 / 3, by norm_num, trivial⟩

theorem fixed_tolerance_nonvacuous : ∃ (ρ : ℝ), ∃ _ : ρ ∈ Set.Ioc (0 : ℝ) 1, True :=
  ⟨1 / 3, by norm_num, trivial⟩

theorem logLog_law_iff_nonvacuous :
    ∃ (c : ℝ), ∃ _ : c ∈ Set.Ico (0 : ℝ) (1 / 2), ∃ (ρ : ℕ → ℝ),
      ∃ _ : ∀ T, ρ T ∈ Set.Icc (0 : ℝ) 1, True :=
  ⟨1 / 4, by norm_num, fun _ => 1 / 3, fun _ => by norm_num, trivial⟩

theorem exact_case_nonvacuous :
    ∃ (T : ℕ), ∃ _ : 2 ≤ T, ∃ (c : ℝ), ∃ _ : c ∈ Set.Icc (0 : ℝ) (1 / 2), True :=
  ⟨5, by norm_num, 1 / 4, by norm_num, trivial⟩

/-! ## Moves, rules and gains -/

theorem sign_holds : sign true = 1 ∧ sign false = -1 := by simp [sign]

theorem sign_fails : sign false ≠ 1 := by norm_num [sign]

theorem move_holds : move [true, false] 0 = 0 ∧ move [true, false] 1 = 1 ∧ move [true, false] 2 = -1 := by
  simp [move, sign]

theorem move_fails : move [true, false] 2 ≠ 1 := by norm_num [move, sign]

/-- A position never exceeds one unit. -/
theorem rule_holds (θ : Rule) (x : List Bool) (t : ℕ) : |position θ x t| ≤ 1 := by
  unfold position
  split_ifs
  · simp
  · exact abs_le.2 (θ _).2

theorem rule_fails : ¬∃ θ : Rule, (θ [] : ℝ) = 2 := by
  rintro ⟨θ, h⟩
  have := (θ []).2.2
  rw [h] at this
  norm_num at this

/-- The position at a date is the same on two prefixes that agree before that date. -/
theorem position_causal (θ : Rule) (x y : List Bool) (t : ℕ) (h : x.take (t - 1) = y.take (t - 1)) :
    position θ x t = position θ y t := by
  simp [position, h]

theorem position_holds : position follow [true, false] 0 = 0 ∧ position follow [true, false] 1 = 0 ∧
    position follow [true, false] 2 = 1 ∧ position follow [true, false] 3 = -1 := by
  simp [position, follow]

/-- At the date 2 the rule does not see the move of the date 2. -/
theorem position_fails : position follow [true, false] 2 ≠ -1 := by norm_num [position, follow]

/-- Buy one unit, hold it for two up moves and sell it: the gain is 2 and two units are traded. -/
theorem netGain_holds : netGain (1 / 4) (fun t => if t = 0 then 0 else 1) (fun _ => 1) 2 = 3 / 2 := by
  norm_num [netGain, Finset.sum_Icc_succ_top]

/-- The costs, the last sale included, are not dropped. -/
theorem netGain_fails : netGain (1 / 4) (fun t => if t = 0 then 0 else 1) (fun _ => 1) 2 ≠ 7 / 4 := by
  norm_num [netGain, Finset.sum_Icc_succ_top]

theorem ruleGain_holds :
    ruleGain (1 / 4) follow [true, true] = 1 / 2 ∧ ruleGain (1 / 4) follow [true, false] = -3 / 2 := by
  norm_num [ruleGain, netGain, Finset.sum_Icc_succ_top, position, move, follow, sign]

theorem ruleGain_fails : ruleGain (1 / 4) follow [true, true] ≠ 3 / 2 := by
  norm_num [ruleGain_holds.1]

theorem clairvoyantGain_holds :
    clairvoyantGain (1 / 4) [true, true] = 3 / 2 ∧ clairvoyantGain (1 / 4) [true, false] = 1 := by
  norm_num [clairvoyantGain, netGain, Finset.sum_Icc_succ_top, move, sign]

theorem clairvoyantGain_fails : clairvoyantGain (1 / 4) [true, false] ≠ 2 := by
  norm_num [clairvoyantGain_holds.2]

theorem tradingGap_holds :
    tradingGap (1 / 4) follow [true, true] = 1 ∧ tradingGap (1 / 4) follow [true, false] = 5 / 2 := by
  norm_num [tradingGap, ruleGain_holds.1, ruleGain_holds.2, clairvoyantGain_holds.1,
    clairvoyantGain_holds.2]

theorem tradingGap_fails : tradingGap (1 / 4) follow [true, true] ≠ 0 := by
  norm_num [tradingGap_holds.1]

/-! ## Laws -/

theorem pairsWithin_holds : PairsWithin 1 (allUp (Fin 2)) := allUp_pairs

theorem pairsWithin_fails : ¬PairsWithin (1 / 2) (oneCoin (Fin 2)) := by
  intro h
  have := h.pair 0 1 (by decide)
  rw [integral_oneCoin (measurable_of_countable _)] at this
  norm_num [sign] at this

theorem isFairLaw_holds :
    IsFairLaw 0 twoCoins ∧ IsFairLaw 1 (oneCoin (Fin 2)) ∧ IsFairLaw 1 (oneCoin ℕ) :=
  ⟨twoCoins_fair, oneCoin_fair, oneCoin_fair⟩

/-- A law with means 1 is not fair, although its pairs satisfy the bound for `ρ = 1`. -/
theorem isFairLaw_fails : ¬IsFairLaw 1 (allUp (Fin 2)) := by
  intro h
  have := h.mean 0
  rw [allUp, integral_dirac] at this
  norm_num [sign] at this

/-- Perfectly correlated moves are not `ρ`-fair for `ρ = 1/2`. -/
theorem isFairLaw_fails_tolerance : ¬IsFairLaw (1 / 2) (oneCoin (Fin 2)) :=
  fun h => pairsWithin_fails h.pairsWithin

private theorem measurable_first (T : ℕ) : Measurable fun (ω : ℕ → Bool) (i : Fin T) => ω i :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)

theorem firstMoves_holds : firstMoves 2 (allUp ℕ) = allUp (Fin 2) := by
  rw [firstMoves, allUp, Measure.map_dirac' (measurable_first 2)]; rfl

private theorem supported_allUp {T : ℕ} (x : List Bool) :
    IsSupported (allUp (Fin T)) x ↔ x <+: List.ofFn fun _ : Fin T => true := by
  rw [IsSupported, allUp, Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
  by_cases h : (fun _ => true) ∈ {ω : Fin T → Bool | x <+: List.ofFn ω}
  · rw [Set.indicator_of_mem h]; exact iff_of_true one_pos h
  · rw [Set.indicator_of_notMem h]; exact iff_of_false (lt_irrefl _) h

theorem isSupported_holds : IsSupported (allUp (Fin 2)) [true] ∧ IsSupported (allUp (Fin 2)) [] := by
  simp only [supported_allUp]; decide

theorem isSupported_fails : ¬IsSupported (allUp (Fin 2)) [false] := by
  rw [supported_allUp]; decide

/-- A list longer than the horizon has probability 0. -/
theorem isSupported_fails_long : ¬IsSupported (allUp (Fin 2)) [true, true, true] := by
  rw [supported_allUp]; decide

theorem firstMoves_fails : firstMoves 2 (allUp ℕ) ≠ oneCoin (Fin 2) := by
  rw [firstMoves_holds]
  intro h
  have := (oneCoin_fair (ι := Fin 2)).mean 0
  rw [← h, allUp, integral_dirac] at this
  norm_num [sign] at this

private theorem supported_oneCoin {T : ℕ} {x : List Bool} (h : IsSupported (oneCoin (Fin T)) x) :
    x <+: List.ofFn (fun _ : Fin T => true) ∨ x <+: List.ofFn fun _ : Fin T => false := by
  by_contra hx
  rw [not_or] at hx
  refine absurd h (not_lt.2 (le_of_eq ?_))
  have h1 : (fun _ => true) ∉ {ω : Fin T → Bool | x <+: List.ofFn ω} := hx.1
  have h2 : (fun _ => false) ∉ {ω : Fin T → Bool | x <+: List.ofFn ω} := hx.2
  rw [oneCoin, coinMix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
    Measure.dirac_apply' _ (Set.toFinite _).measurableSet, Set.indicator_of_notMem h1,
    Set.indicator_of_notMem h2]
  simp

private theorem prefix_two {x : List Bool} {a b : Bool} (h : x <+: [a, b]) :
    x = [] ∨ x = [a] ∨ x = [a, b] := by
  rw [← List.mem_inits] at h
  simpa using h

/-- If all moves are equal, the rule `follow` never has a negative net gain, even at the cost `1/2`. -/
theorem isSolvent_holds : IsSolvent (1 / 2) follow (oneCoin (Fin 2)) := by
  intro x hx
  rcases supported_oneCoin hx with h | h
  all_goals
    rcases prefix_two (by simpa [List.ofFn_succ] using h) with rfl | rfl | rfl <;>
      norm_num [ruleGain, netGain, Finset.sum_Icc_succ_top, position, move, follow, sign]

/-- For two independent fair moves the rule `follow` can lose, even without costs. -/
theorem isSolvent_fails : ¬IsSolvent 0 follow twoCoins := by
  intro h
  have hs : IsSupported twoCoins [true, false] := by
    rw [IsSupported, twoCoins, coinMix, coinMix]
    simp [Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
  have := h _ hs
  norm_num [ruleGain, netGain, Finset.sum_Icc_succ_top, position, move, follow, sign] at this

/-- The rule `follow` misses only the first of two equal moves. -/
theorem expectedGap_holds : expectedGap 0 follow (oneCoin (Fin 2)) = 1 := by
  rw [expectedGap, integral_oneCoin (measurable_of_countable _)]
  norm_num [tradingGap, clairvoyantGain, ruleGain, netGain, Finset.sum_Icc_succ_top, position, move,
    follow, sign, List.ofFn_succ]

theorem expectedGap_fails : expectedGap 0 follow (oneCoin (Fin 2)) ≠ 0 := by
  norm_num [expectedGap_holds]

/-! ## The least gap for one move -/

private theorem gap_single (θ : Rule) (b : Bool) : tradingGap 0 θ [b] = 1 - θ [] * sign b := by
  cases b <;> norm_num [tradingGap, clairvoyantGain, ruleGain, netGain, position, move, sign]

private theorem expectedGap_single (θ : Rule) {P : Measure (Fin 1 → Bool)} (hP : IsFairLaw 0 P) :
    expectedGap 0 θ P = 1 := by
  have := hP.pairsWithin.isProbabilityMeasure
  have h (ω : Fin 1 → Bool) : tradingGap 0 θ (List.ofFn ω) = 1 - θ [] * sign (ω 0) := by
    rw [← gap_single]; simp [List.ofFn_succ]
  simp only [expectedGap, h]
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const_mul, hP.mean 0]
  simp

/-- Without costs, every rule has the expected gap 1 for one fair move. -/
theorem allGaps_holds : allGaps 0 1 0 = {1} := by
  ext g
  constructor
  · rintro ⟨P, θ, hP, rfl⟩
    exact expectedGap_single θ hP
  · rintro rfl
    exact ⟨_, flat, oneCoin_fair_single, (expectedGap_single flat oneCoin_fair_single).symm⟩

theorem allGaps_fails : ¬(0 : ℝ) ∈ allGaps 0 1 0 := by norm_num [allGaps_holds]

theorem solventGaps_holds : solventGaps 0 1 0 = {1} := by
  ext g
  constructor
  · rintro ⟨P, θ, hP, _, rfl⟩
    exact expectedGap_single θ hP
  · rintro rfl
    exact ⟨_, flat, oneCoin_fair_single, flat_solvent _ _,
      (expectedGap_single flat oneCoin_fair_single).symm⟩

theorem solventGaps_fails : ¬(0 : ℝ) ∈ solventGaps 0 1 0 := by norm_num [solventGaps_holds]

theorem leastGap_holds : leastGap 0 1 0 = 1 := by rw [leastGap, solventGaps_holds, csInf_singleton]

theorem leastGap_fails : leastGap 0 1 0 ≠ 0 := by norm_num [leastGap_holds]

theorem leastGapWithoutSolvency_holds : leastGapWithoutSolvency 0 1 0 = 1 := by
  rw [leastGapWithoutSolvency, allGaps_holds, csInf_singleton]

theorem leastGapWithoutSolvency_fails : leastGapWithoutSolvency 0 1 0 ≠ 0 := by
  norm_num [leastGapWithoutSolvency_holds]

/-! ## The rate function -/

theorem logStar_holds : logStar (1 / 2) = 0 ∧ logStar 16 = 3 :=
  ⟨logStar_spec.2.1 _ (by norm_num), logStar_spec.2.2.2.2.1⟩

theorem logStar_fails : logStar 16 ≠ 2 := by norm_num [logStar_holds.2]

private theorem logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num)]

private theorem logLog_tower (n : ℕ) : logLog ((2 : ℝ) ^ 2 ^ n) = n := by
  have h : (2 : ℝ) ≤ 2 ^ 2 ^ n := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (Nat.one_le_two_pow (n := n))
  rw [logLog, max_eq_left h, logb_two_pow, Nat.cast_pow, Nat.cast_ofNat, logb_two_pow]

theorem logLog_holds : logLog 0 = 0 ∧ logLog 4 = 1 ∧ logLog 65536 = 4 := by
  refine ⟨by simp [logLog], ?_, ?_⟩
  · have := logLog_tower 1; norm_num at this; exact this
  · have := logLog_tower 4; norm_num at this; exact this

theorem logLog_fails : logLog 65536 ≠ 16 := by norm_num [logLog_holds.2.2]

theorem pairHorizon_holds : pairHorizon 16 0 = 16 ∧ pairHorizon 16 (1 / 4) = 4 ∧
    pairHorizon 16 (1 / 100) = 16 := by
  norm_num [pairHorizon]

theorem pairHorizon_fails : pairHorizon 16 (1 / 4) ≠ 16 := by norm_num [pairHorizon_holds.2.1]

theorem starExcess_holds : starExcess 65536 (1 / 4) = 2 ∧ starExcess 4 (1 / 16) = 0 ∧
    starExcess 65536 0 = 0 := by
  obtain ⟨-, -, -, h4, h16, h65536⟩ := logStar_spec
  norm_num [starExcess, h4, h16, h65536]

theorem starExcess_fails : starExcess 65536 (1 / 4) ≠ 4 := by norm_num [starExcess_holds.1]

theorem rate_holds : rate 65536 0 = 4 ∧ rate 65536 (1 / 4) = 5 / 2 := by
  have h0 : pairHorizon 65536 0 = 65536 := by norm_num [pairHorizon]
  have h1 : pairHorizon 65536 (1 / 4) = 4 := by norm_num [pairHorizon]
  constructor
  · rw [rate, h0, logLog_holds.2.2, starExcess_holds.2.2]; norm_num
  · rw [rate, h1, logLog_holds.2.1, starExcess_holds.1]; norm_num

/-- The factor `1 - ρ` is present: without it the value would be 3. -/
theorem rate_fails : rate 65536 (1 / 4) ≠ 3 := by norm_num [rate_holds.2]

end PairwiseFairSolventTradingGapSynthesis.Sanity
