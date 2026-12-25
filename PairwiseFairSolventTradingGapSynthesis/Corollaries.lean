/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.Main
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The corollaries

A fixed tolerance `ρ ∈ (0, 1]` replaces `log log` by `log*`. For a fixed cost `c ∈ [0, 1/2)`, the `log log` law
holds up to a bounded error if and only if, for some `δ > 0`, the tolerance is at most `T^(-δ)` for all sufficiently
large horizons `T`. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open MeasureTheory Filter

/-- **Any fixed tolerance replaces `log log` by `log*`.** For each `ρ ∈ (0, 1]` there is a constant `C`, which
depends on `ρ` only, such that `D_c(T; ρ)` differs from `2(1 - 2c)(1 - ρ) log* T` by at most `C` for all
integers `T ≥ 2` and all `c ∈ [0, 1/2]`. -/
theorem fixed_tolerance (ρ : ℝ) (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∀ c ∈ Set.Icc (0 : ℝ) (1 / 2),
      |leastGap c T ρ - 2 * (1 - 2 * c) * (1 - ρ) * logStar T| ≤ C := by
  refine ⟨19 + 2 * (logLog (1 / ρ) + logStar (1 / ρ)), fun T hT c hc => ?_⟩
  have h := near_fair_crossover T hT ρ ⟨hρ.1.le, hρ.2⟩ c hc
  have h1 : 0 ≤ logLog (pairHorizon T ρ) := logLog_nonneg _
  have h2 : logLog (pairHorizon T ρ) ≤ logLog (1 / ρ) := by
    rw [pairHorizon, ite_eq_right hρ.1.ne']; exact logLog_mono (min_le_right _ _)
  have h3 : (logStar T : ℝ) - logStar (1 / ρ) ≤ starExcess T ρ := by
    rw [starExcess, ite_eq_right hρ.1.ne']; exact le_max_right _ _
  have h0 : (0 : ℝ) ≤ logStar (1 / ρ) := Nat.cast_nonneg _
  have h4 : starExcess T ρ ≤ logStar T := by
    rw [starExcess, ite_eq_right hρ.1.ne']; exact max_le (Nat.cast_nonneg _) (by linarith)
  have h5 : 0 ≤ 1 - ρ := by linarith [hρ.2]
  have h6 := mul_le_mul_of_nonneg_left h3 h5
  have h7 := mul_le_mul_of_nonneg_left h4 h5
  have h8 : (1 - ρ) * (logStar (1 / ρ) : ℝ) ≤ logStar (1 / ρ) :=
    mul_le_of_le_one_left h0 (by linarith [hρ.1])
  have h9 : |rate T ρ - (1 - ρ) * logStar T| ≤ logLog (1 / ρ) + logStar (1 / ρ) := by
    rw [rate, abs_le]; constructor <;> linarith
  have h10 : |2 * (1 - 2 * c) * (rate T ρ - (1 - ρ) * logStar T)| ≤
      2 * (logLog (1 / ρ) + logStar (1 / ρ)) := by
    rw [abs_mul, abs_of_nonneg (by linarith [hc.2])]
    exact mul_le_mul (by linarith [hc.1]) h9 (abs_nonneg _) two_pos.le
  calc _ = |(leastGap c T ρ - 2 * (1 - 2 * c) * rate T ρ) +
        2 * (1 - 2 * c) * (rate T ρ - (1 - ρ) * logStar T)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h h10)

theorem logStar_two_mul_le (z : ℝ) : logStar (2 * z) ≤ logStar z + 1 := by
  rcases le_or_gt z 1 with h | h
  · have h1 := logStar_mono (show 2 * z ≤ 2 by linarith)
    rw [logStar_spec.2.2.1] at h1
    omega
  · rcases le_or_gt z 2 with h' | h'
    · have h1 := logStar_mono (show 2 * z ≤ 4 by linarith)
      rw [logStar_spec.2.2.2.1] at h1
      have h2 : logStar z ≠ 0 := fun h0 => by
        have := iterate_logStar_le_one z
        rw [h0] at this
        exact absurd h (not_lt.2 this)
      omega
    · exact (logStar_mono (two_mul_le_two_rpow h'.le)).trans (logStar_two_rpow_le z)

theorem logStar_add_le (y g : ℝ) : logStar (y + g) ≤ logStar y + logStar g + 1 := by
  rcases le_total y g with h | h
  · have := (logStar_mono (show y + g ≤ 2 * g by linarith)).trans (logStar_two_mul_le g); omega
  · have := (logStar_mono (show y + g ≤ 2 * y by linarith)).trans (logStar_two_mul_le y); omega

theorem logStar_natCast_le (n : ℕ) : logStar (n : ℝ) ≤ n := by
  induction n with
  | zero => rw [logStar_eq_zero (by simp)]
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self (n := n)
    exact ((logStar_mono h1).trans (logStar_two_rpow_le _)).trans (by omega)

/-- This replaces the limit `g - log* g → ∞` in the proof of (C2). -/
theorem logStar_le_half {g : ℝ} (hg : 0 ≤ g) : (logStar g : ℝ) ≤ g / 2 + 3 := by
  rcases le_or_gt g 1 with h | h
  · rw [logStar_eq_zero h]; push_cast; linarith
  · have h1 : Real.logb 2 g ≤ g / 2 + 1 := by
      rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith), Real.rpow_add two_pos, Real.rpow_one]
      have h2 : g / 2 ≤ (2 : ℝ) ^ (g / 2) := by
        have h3 := Real.add_one_le_exp (g / 2 * Real.log 2)
        have h4 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := 1) le_rfl
        rcases le_or_gt (g / 2) 1 with h5 | h5
        · exact h5.trans (Real.one_le_rpow one_le_two (by linarith))
        · linarith [add_one_le_two_rpow h5.le]
      linarith
    rw [logStar_of_one_lt h]
    have h2 : 0 ≤ g / 2 + 1 := by linarith
    have h3 := (logStar_mono (h1.trans (Nat.le_ceil _))).trans (logStar_natCast_le _)
    have h4 : (logStar (Real.logb 2 g) : ℝ) ≤ ⌈g / 2 + 1⌉₊ := by exact_mod_cast h3
    push_cast
    linarith [Nat.ceil_lt_add_one h2]

theorem logb_gt_one {x : ℝ} (h : 2 < x) : 1 < Real.logb 2 x := by
  rw [Real.lt_logb_iff_rpow_lt one_lt_two (by linarith)]; simpa using h

/-- The form of inequality (9) of the written proof that Lean uses. -/
theorem rate_le_mean {T : ℕ} (hT : 2 < T) {ρ : ℝ} (hρ : 1 / (T : ℝ) < ρ) :
    logLog (1 / ρ) ≤ logLog T ∧ rate T ρ ≤ (logLog T + logLog (1 / ρ)) / 2 + 6 := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT2 : (2 : ℝ) < T := by exact_mod_cast hT
  have h0 : 0 < ρ := lt_trans (by positivity) hρ
  have hle : 1 / ρ ≤ T := by
    rw [div_lt_iff₀ hT0] at hρ
    rw [div_le_iff₀ h0]; linarith
  have hy := logLog_mono hle
  refine ⟨hy, ?_⟩
  have e1 : logStar (T : ℝ) = logStar (logLog T) + 2 := by
    rw [logStar_of_one_lt (by linarith), logStar_of_one_lt (logb_gt_one hT2), logLog_eq hT2.le]
  have e2 : logStar (logLog (1 / ρ)) ≤ logStar (1 / ρ) := by
    rcases le_or_gt (1 / ρ) 2 with h | h
    · have : logLog (1 / ρ) = 0 := by
        rw [logLog, max_eq_right h, Real.logb_self_eq_one one_lt_two, Real.logb_one]
      rw [this, logStar_eq_zero zero_le_one]; omega
    · rw [logStar_of_one_lt (x := 1 / ρ) (by linarith), logStar_of_one_lt (logb_gt_one h),
        logLog_eq h.le]
      omega
  have e3 := logStar_add_le (logLog (1 / ρ)) (logLog T - logLog (1 / ρ))
  rw [add_sub_cancel] at e3
  have e4 := logStar_le_half (sub_nonneg.2 hy)
  have e5 : (logStar (T : ℝ) : ℝ) ≤ logStar (1 / ρ) + logStar (logLog T - logLog (1 / ρ)) + 3 := by
    exact_mod_cast (by omega :
      logStar (T : ℝ) ≤ logStar (1 / ρ) + logStar (logLog T - logLog (1 / ρ)) + 3)
  have e6 : starExcess T ρ ≤ (logLog T - logLog (1 / ρ)) / 2 + 6 := by
    rw [starExcess, ite_eq_right h0.ne']
    exact max_le (by linarith) (by linarith)
  have e7 : 0 ≤ starExcess T ρ := by
    rw [starExcess, ite_eq_right h0.ne']; exact le_max_left _ _
  have e8 : (1 - ρ) * starExcess T ρ ≤ starExcess T ρ := mul_le_of_le_one_left e7 (by linarith)
  rw [rate, pairHorizon, ite_eq_right h0.ne', min_eq_right hle]
  linarith

theorem rate_eq_of_le {T : ℕ} (hT : 0 < T) {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (T : ℝ)) :
    rate T ρ = logLog T := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp [rate, pairHorizon, starExcess]
  · have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    have hle : (T : ℝ) ≤ 1 / ρ := by
      rw [le_div_iff₀ hT0] at hρ
      rw [le_div_iff₀ h]; linarith
    have h1 : (logStar (T : ℝ) : ℝ) ≤ logStar (1 / ρ) := by exact_mod_cast logStar_mono hle
    rw [rate, pairHorizon, starExcess, ite_eq_right h.ne', ite_eq_right h.ne', min_eq_left hle,
      max_eq_left (by linarith), mul_zero, add_zero]

theorem logLog_rpow {x δ : ℝ} (hx : 2 < x) (hδ : 0 < δ) (h : 2 ≤ x ^ δ) :
    logLog (x ^ δ) = Real.logb 2 δ + logLog x := by
  have h1 := logb_gt_one hx
  rw [logLog_eq h, logLog_eq hx.le, Real.logb_rpow_eq_mul_logb_of_pos (by linarith),
    Real.logb_mul hδ.ne' (by linarith)]

/-- **How much fairness the `log log` law needs.** Fix `c ∈ [0, 1/2)` and tolerances `ρ_T ∈ [0, 1]`. Then
`D_c(T; ρ_T) = 2(1 - 2c) log₂ log₂ T + O(1)` as `T → ∞` if and only if there is `δ > 0` with `ρ_T ≤ T^(-δ)` for
all sufficiently large `T`. -/
theorem logLog_law_iff (c : ℝ) (hc : c ∈ Set.Ico (0 : ℝ) (1 / 2)) (ρ : ℕ → ℝ)
    (hρ : ∀ T, ρ T ∈ Set.Icc (0 : ℝ) 1) :
    (∃ C : ℝ, ∀ᶠ T : ℕ in atTop,
      |leastGap c T (ρ T) - 2 * (1 - 2 * c) * Real.logb 2 (Real.logb 2 T)| ≤ C) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℕ in atTop, ρ T ≤ (T : ℝ) ^ (-δ) := by
  have hκ : 0 < 2 * (1 - 2 * c) := by linarith [hc.2]
  have hc' : c ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hc.1, hc.2.le⟩
  have hbig : ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℕ in atTop, (2 : ℝ) < (T : ℝ) ^ δ := fun δ hδ =>
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 2
  constructor
  · rintro ⟨C, hC⟩
    set B := max 0 (2 * ((C + 19) / (2 * (1 - 2 * c))) + 12) with hB
    have hB0 : 0 ≤ B := le_max_left _ _
    set δ := (2 : ℝ) ^ (-B) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    refine ⟨δ, hδ0, ?_⟩
    filter_upwards [hC, eventually_gt_atTop 2, hbig δ hδ0] with T h hT hTδ
    have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hT2 : (2 : ℝ) < T := by exact_mod_cast hT
    rcases le_or_gt (ρ T) (1 / (T : ℝ)) with hle | hgt
    · refine hle.trans ?_
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    · obtain ⟨-, h2⟩ := rate_le_mean hT hgt
      have h0 : 0 < ρ T := lt_trans (by positivity) hgt
      have h3 := near_fair_crossover T (by omega) (ρ T) (hρ T) c hc'
      rw [← logLog_eq hT2.le] at h
      have h4 : logLog T - rate T (ρ T) ≤ (C + 19) / (2 * (1 - 2 * c)) := by
        rw [le_div_iff₀ hκ]
        linarith [(abs_le.1 h).1, (abs_le.1 h3).2]
      have h5 : logLog T - B ≤ logLog (1 / ρ T) := by
        have := le_max_right 0 (2 * ((C + 19) / (2 * (1 - 2 * c))) + 12)
        rw [← hB] at this
        linarith
      have h6 : Real.logb 2 δ = -B := by rw [hδ, Real.logb_rpow two_pos (by norm_num)]
      have h7 := logLog_rpow hT2 hδ0 hTδ.le
      have h8 : (T : ℝ) ^ δ ≤ 1 / ρ T := by
        by_contra hlt
        have h9 : max (1 / ρ T) 2 < (T : ℝ) ^ δ := max_lt (not_le.1 hlt) hTδ
        have h10 : 2 ≤ max (1 / ρ T) 2 := le_max_right _ _
        have h11 : logLog (1 / ρ T) < logLog ((T : ℝ) ^ δ) := by
          rw [logLog, logLog_eq hTδ.le]
          exact Real.logb_lt_logb one_lt_two (Real.logb_pos one_lt_two (by linarith))
            (Real.logb_lt_logb one_lt_two (by linarith) h9)
        linarith
      rw [Real.rpow_neg hT0.le, ← one_div, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ h0] at h8
      linarith
  · rintro ⟨δ, hδ0, hδ⟩
    set δ' := min δ 1 with hδ'
    have hd0 : 0 < δ' := lt_min hδ0 one_pos
    have hd1 : δ' ≤ 1 := min_le_right _ _
    refine ⟨19 + 2 * (1 - 2 * c) * (6 + |Real.logb 2 δ'|), ?_⟩
    filter_upwards [hδ, eventually_gt_atTop 2, hbig δ' hd0] with T h hT hTδ
    have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hT2 : (2 : ℝ) < T := by exact_mod_cast hT
    have h3 := near_fair_crossover T (by omega) (ρ T) (hρ T) c hc'
    have habs := abs_nonneg (Real.logb 2 δ')
    have key : |rate T (ρ T) - logLog T| ≤ 6 + |Real.logb 2 δ'| := by
      rcases le_or_gt (ρ T) (1 / (T : ℝ)) with hle | hgt
      · rw [rate_eq_of_le (by omega) (hρ T).1 hle, sub_self, abs_zero]; positivity
      · obtain ⟨h1, h2⟩ := rate_le_mean hT hgt
        have h0 : 0 < ρ T := lt_trans (by positivity) hgt
        have h4 : (T : ℝ) ^ δ' ≤ pairHorizon T (ρ T) := by
          rw [pairHorizon, ite_eq_right h0.ne']
          refine le_min ?_ ?_
          · simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T) hd1
          · rw [le_div_iff₀ h0]
            have h5 : ρ T ≤ (T : ℝ) ^ (-δ') := h.trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_left _ _)))
            calc (T : ℝ) ^ δ' * ρ T ≤ (T : ℝ) ^ δ' * (T : ℝ) ^ (-δ') :=
                  mul_le_mul_of_nonneg_left h5 (by positivity)
              _ = 1 := by rw [← Real.rpow_add hT0]; simp
        have h5 := logLog_mono h4
        rw [logLog_rpow hT2 hd0 hTδ.le] at h5
        have h6 : 0 ≤ (1 - ρ T) * starExcess T (ρ T) := by
          refine mul_nonneg (sub_nonneg.2 (hρ T).2) ?_
          rw [starExcess, ite_eq_right h0.ne']; exact le_max_left _ _
        have h7 := neg_abs_le (Real.logb 2 δ')
        rw [abs_le]
        constructor
        · rw [rate]; linarith
        · linarith
    rw [← logLog_eq hT2.le]
    calc _ = |(leastGap c T (ρ T) - 2 * (1 - 2 * c) * rate T (ρ T)) +
          2 * (1 - 2 * c) * (rate T (ρ T) - logLog T)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h3 (by
          rw [abs_mul, abs_of_pos hκ]; exact mul_le_mul_of_nonneg_left key hκ.le))

end PairwiseFairSolventTradingGapSynthesis
