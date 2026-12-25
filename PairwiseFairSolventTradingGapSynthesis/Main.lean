/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.UpperBound

/-! # The main theorems

The crossover, its lower half without solvency, its upper half by one law and one rule, and the exact case. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open MeasureTheory Filter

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
  obtain ⟨C, hC⟩ := exists_good_chain hρ
  refine ⟨C.law, C.rule, C.isFairLaw, fun c hc => ⟨fun x hx => ?_, fun T _ x hxT hx => ?_, fun T _ => ?_⟩⟩
  · obtain ⟨z, hz⟩ := C.exists_of_isSupported hx
    have := C.solvent hc z x.length
    rwa [← hz] at this
  · subst hxT
    obtain ⟨z, hz⟩ := C.exists_of_isSupported hx
    have h1 := C.gap_le hc z x.length
    rw [← hz] at h1
    have h2 := (C.sum_alive_le z x.length).trans (hC x.length).1
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [hc.2] : 0 ≤ 2 * (1 - 2 * c))
    linarith [hc.1, hc.2]
  · have h1 := C.expectedGap_le hc T
    have h2 := (hC T).2
    rw [← C.sum_alive_eq] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [hc.2] : 0 ≤ 2 * (1 - 2 * c))
    linarith [hc.1, hc.2]

/-- The first moves of a fair law are fair. -/
theorem IsFairLaw.first {ρ : ℝ} {P : Measure (ℕ → Bool)} (h : IsFairLaw ρ P) (T : ℕ) :
    IsFairLaw ρ (firstMoves T P) := by
  have hP := h.pairsWithin.isProbabilityMeasure
  have hm : Measurable fun (ω : ℕ → Bool) (i : Fin T) => ω i := by fun_prop
  have hint : ∀ f : (Fin T → Bool) → ℝ, ∫ x, f x ∂firstMoves T P = ∫ ω, f fun i => ω i ∂P := fun f =>
    integral_map hm.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  refine ⟨⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun s t hst => ?_⟩,
    fun t => ?_⟩
  · rw [hint fun x => sign (x s) * sign (x t)]
    exact h.pairsWithin.pair s t hst
  · rw [hint fun x => sign (x t)]
    exact h.mean t

theorem IsFairLaw.mono {ι : Type} [LT ι] {ρ ρ' : ℝ} {P : Measure (ι → Bool)} (h : IsFairLaw ρ P)
    (hρ : ρ ≤ ρ') : IsFairLaw ρ' P :=
  ⟨⟨h.pairsWithin.isProbabilityMeasure, fun s t hst => (h.pairsWithin.pair s t hst).trans hρ⟩, h.mean⟩

/-- A prefix of positive probability at the horizon `T` has positive probability at its own length. -/
theorem IsSupported.at_length {T : ℕ} {P : Measure (ℕ → Bool)} {x : List Bool}
    (h : IsSupported (firstMoves T P) x) : IsSupported (firstMoves x.length P) x := by
  have hm : ∀ T : ℕ, Measurable fun (ω : ℕ → Bool) (i : Fin T) => ω i := fun T => by fun_prop
  unfold IsSupported firstMoves at h ⊢
  rw [Measure.map_apply (hm _) .of_discrete] at h ⊢
  refine h.trans_le (measure_mono fun ω hω => ?_)
  change x <+: List.ofFn _ at hω
  change x <+: List.ofFn _
  have hl := hω.length_le
  rw [List.length_ofFn] at hl
  have h1 := List.prefix_iff_eq_take.1 hω
  have h2 : (List.ofFn fun i : Fin T => ω i).take x.length = List.ofFn fun i : Fin x.length => ω i := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2; simp
  rw [← h2, ← h1]

theorem expectedGap_nonneg {T : ℕ} {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) (θ : Rule)
    (P : Measure (Fin T → Bool)) : 0 ≤ expectedGap c θ P :=
  integral_nonneg fun _ => tradingGap_nonneg hc θ _

theorem solventGaps_subset (c : ℝ) (T : ℕ) (ρ : ℝ) : solventGaps c T ρ ⊆ allGaps c T ρ := by
  rintro g ⟨P, θ, hP, -, hg⟩
  exact ⟨P, θ, hP, hg⟩

theorem allGaps_bddBelow {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) (T : ℕ) (ρ : ℝ) :
    0 ∈ lowerBounds (allGaps c T ρ) := by
  rintro g ⟨P, θ, -, rfl⟩
  exact expectedGap_nonneg hc θ P

theorem solventGaps_nonempty {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) (T : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (solventGaps c T ρ).Nonempty := by
  obtain ⟨P, θ, hP, h⟩ := upper_bound 0 (by simp)
  exact ⟨_, firstMoves T P, θ, (hP.first T).mono hρ, fun x hx => ((h c hc).1 x hx.at_length).1, rfl⟩

/-- For every horizon `T`, every tolerance `ρ ≥ 0` and every cost `c ∈ [0, 1/2]`, the numbers `D_c(T; ρ)` and
`D°_c(T; ρ)` are true infima: the sets of gaps are not empty and are bounded below by 0. Also
`0 ≤ D°_c(T; ρ) ≤ D_c(T; ρ)`. -/
theorem leastGap_isGLB (T : ℕ) (ρ c : ℝ) (hρ : 0 ≤ ρ) (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsGLB (solventGaps c T ρ) (leastGap c T ρ) ∧
    IsGLB (allGaps c T ρ) (leastGapWithoutSolvency c T ρ) ∧
    0 ≤ leastGapWithoutSolvency c T ρ ∧
    leastGapWithoutSolvency c T ρ ≤ leastGap c T ρ := by
  have h1 := solventGaps_nonempty hc T hρ
  have h2 := h1.mono (solventGaps_subset c T ρ)
  have h3 : BddBelow (allGaps c T ρ) := ⟨0, allGaps_bddBelow hc T ρ⟩
  exact ⟨isGLB_csInf h1 (h3.mono (solventGaps_subset c T ρ)), isGLB_csInf h2 h3,
    le_csInf h2 (allGaps_bddBelow hc T ρ), csInf_le_csInf h3 h1 (solventGaps_subset c T ρ)⟩

/-- **Lower bound without solvency.** Let `T ≥ 2`, `ρ ∈ [0, 1]` and `c ∈ [0, 1/2]`. For every probability law of
length `T` with `|E r_s r_t| ≤ ρ` for all `s < t`, even with means different from 0, and for every rule, solvent
or not, the expected gap is at least `2(1 - 2c)(Λ(T, ρ) - 9.4)`. So `D°_c(T; ρ)` has the same lower bound. -/
theorem lower_bound (T : ℕ) (hT : 2 ≤ T) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (∀ P : Measure (Fin T → Bool), PairsWithin ρ P → ∀ θ : Rule,
      2 * (1 - 2 * c) * (rate T ρ - 9.4) ≤ expectedGap c θ P) ∧
    2 * (1 - 2 * c) * (rate T ρ - 9.4) ≤ leastGapWithoutSolvency c T ρ := by
  refine ⟨fun P hP θ => lower_bound_law hT hρ hc P hP θ, ?_⟩
  refine le_csInf ((solventGaps_nonempty hc T hρ.1).mono (solventGaps_subset c T ρ)) ?_
  rintro g ⟨P, θ, hP, rfl⟩
  exact lower_bound_law hT hρ hc P hP.pairsWithin θ

/-- **Main theorem.** For all integers `T ≥ 2`, all `ρ` in `[0, 1]` and all `c` in `[0, 1/2]`, the least
expected gap `D_c(T; ρ)` differs from `2(1 - 2c) Λ(T, ρ)` by at most 19. -/
theorem near_fair_crossover (T : ℕ) (hT : 2 ≤ T) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |leastGap c T ρ - 2 * (1 - 2 * c) * rate T ρ| ≤ 19 := by
  obtain ⟨hG, -, -, hle⟩ := leastGap_isGLB T ρ c hρ.1 hc
  have h1 := (lower_bound T hT ρ hρ c hc).2.trans hle
  obtain ⟨P, θ, hP, h⟩ := upper_bound ρ hρ
  have h2 : leastGap c T ρ ≤ expectedGap c θ (firstMoves T P) :=
    hG.1 ⟨firstMoves T P, θ, hP.first T, fun x hx => ((h c hc).1 x hx.at_length).1, rfl⟩
  have h3 := h2.trans ((h c hc).2.2 T hT)
  rw [abs_le]
  constructor
  · norm_num at h1
    linarith [hc.1, hc.2]
  · linarith

theorem logLog_eq {x : ℝ} (hx : 2 ≤ x) : logLog x = Real.logb 2 (Real.logb 2 x) := by
  rw [logLog, max_eq_left hx]

/-- **The exact case.** If all pairs are uncorrelated, that is for `ρ = 0`, the least expected gap differs from
`2(1 - 2c) log₂ log₂ T` by at most 19, for all integers `T ≥ 2` and all `c ∈ [0, 1/2]`. -/
theorem exact_case (T : ℕ) (hT : 2 ≤ T) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |leastGap c T 0 - 2 * (1 - 2 * c) * Real.logb 2 (Real.logb 2 T)| ≤ 19 := by
  have h := near_fair_crossover T hT 0 (by simp) c hc
  have h1 : rate T 0 = Real.logb 2 (Real.logb 2 T) := by
    rw [← logLog_eq (by exact_mod_cast hT)]; simp [rate, pairHorizon, starExcess]
  rwa [h1] at h

end PairwiseFairSolventTradingGapSynthesis
