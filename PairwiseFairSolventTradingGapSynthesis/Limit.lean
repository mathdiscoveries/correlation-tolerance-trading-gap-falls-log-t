/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PairwiseFairSolventTradingGapSynthesis.Epoch
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # One infinite law and one rule from a sequence of stages

The infinite sequence of moves of Steps 7 and 8 of the written proof is a function of the outcome of the first
stage and of independent uniform labels, one for each epoch. The rule reads its position off the past, which is
possible because the positions are causal. -/

@[expose] public section

namespace PairwiseFairSolventTradingGapSynthesis

open Finset MeasureTheory ProbabilityTheory

/-- A sequence of stages, each of which extends the one before it. -/
structure Chain (ρ : ℝ) where
  S : ℕ → Stage
  K : ℕ → ℕ
  K_pos : ∀ n, 0 < K n
  good : ∀ n, (S n).Good
  fair : ∀ n, (S n).Fair ρ
  B_zero : (S 0).B = 0
  extends_ : ∀ n, Extends (S n) (S (n + 1)) (K n)

instance (S : Stage) : MeasurableSpace S.Ω := ⊤

instance (S : Stage) : DiscreteMeasurableSpace S.Ω := ⟨fun _ => trivial⟩

namespace Chain

variable {ρ : ℝ} (C : Chain ρ)

/-- The outcomes of the whole construction: the first stage and one label for each epoch. -/
abbrev Z : Type := (C.S 0).Ω × ((n : ℕ) → Fin (C.K n))

theorem neK (n : ℕ) : Nonempty (Fin (C.K n)) := ⟨⟨0, C.K_pos n⟩⟩

/-- The uniform law of the first stage times the uniform laws of the labels. -/
noncomputable def μ : Measure C.Z :=
  (uniformOn (Set.univ : Set (C.S 0).Ω)).prod
    (Measure.infinitePi fun n => uniformOn (Set.univ : Set (Fin (C.K n))))

/-- The names of the outcomes of the stage `n + 1`. -/
noncomputable def e (n : ℕ) : (C.S (n + 1)).Ω ≃ (C.S n).Ω × Fin (C.K n) := (C.extends_ n).choose

/-- The outcome of the stage `n`. -/
noncomputable def ψ : (n : ℕ) → C.Z → (C.S n).Ω
  | 0, z => z.1
  | n + 1, z => (C.e n).symm (ψ n z, z.2 n)

theorem e_ψ (n : ℕ) (z : C.Z) : C.e n (C.ψ (n + 1) z) = (C.ψ n z, z.2 n) := by
  rw [ψ, Equiv.apply_symm_apply]

theorem B_succ (n : ℕ) : (C.S (n + 1)).B = (C.S n).B + C.K n := (C.extends_ n).choose_spec.1

theorem D_succ (n : ℕ) : (C.S (n + 1)).D = (C.S n).D + 12 * C.K n := by
  simp only [Stage.D, C.B_succ]; ring

theorem D_zero : (C.S 0).D = 20 := by simp [Stage.D, C.B_zero]

theorem D_mono : Monotone fun n => (C.S n).D :=
  monotone_nat_of_le_succ fun n => by simp only [C.D_succ]; omega

theorem lt_D (n : ℕ) : n < (C.S n).D := by
  induction n with
  | zero => rw [C.D_zero]; omega
  | succ n ih => rw [C.D_succ]; have := C.K_pos n; omega

theorem r_step (n : ℕ) (z : C.Z) {t : ℕ} (ht : t < (C.S n).D) :
    (C.S (n + 1)).r t (C.ψ (n + 1) z) = (C.S n).r t (C.ψ n z) := by
  have := (C.extends_ n).choose_spec.2.1 t ht (C.ψ (n + 1) z)
  rw [this]
  exact congrArg (fun q => (C.S n).r t q.1) (C.e_ψ n z)

theorem p_step (n : ℕ) (z : C.Z) {t : ℕ} (ht : t < (C.S n).D) :
    (C.S (n + 1)).p t (C.ψ (n + 1) z) = (C.S n).p t (C.ψ n z) := by
  have := (C.extends_ n).choose_spec.2.2.1 t ht (C.ψ (n + 1) z)
  rw [this]
  exact congrArg (fun q => (C.S n).p t q.1) (C.e_ψ n z)

theorem mis_step (n : ℕ) (z : C.Z) (t : ℕ) :
    (C.S (n + 1)).mis t (C.ψ (n + 1) z) ≤ (C.S n).mis t (C.ψ n z) +
      if (C.S n).D < t ∧ (C.S n).abs (C.ψ n z) = false then 1 else 0 := by
  have := (C.extends_ n).choose_spec.2.2.2 t (C.ψ (n + 1) z)
  refine this.trans (le_of_eq ?_)
  exact congrArg (fun q : (C.S n).Ω × Fin (C.K n) => (C.S n).mis t q.1 +
    if (C.S n).D < t ∧ (C.S n).abs q.1 = false then 1 else 0) (C.e_ψ n z)

/-- The infinite sequence of moves. -/
noncomputable def moves (z : C.Z) (t : ℕ) : Bool := (C.S t).r t (C.ψ t z)

/-- The infinite sequence of positions. -/
noncomputable def poss (z : C.Z) (t : ℕ) : Option Bool := (C.S t).p t (C.ψ t z)

theorem moves_poss_eq (z : C.Z) (n t : ℕ) (ht : t < (C.S n).D) :
    C.moves z t = (C.S n).r t (C.ψ n z) ∧ C.poss z t = (C.S n).p t (C.ψ n z) := by
  have up : ∀ k m, t < (C.S m).D → (C.S (m + k)).r t (C.ψ (m + k) z) = (C.S m).r t (C.ψ m z) ∧
      (C.S (m + k)).p t (C.ψ (m + k) z) = (C.S m).p t (C.ψ m z) := by
    intro k m hm
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have h : t < (C.S (m + k)).D := hm.trans_le (C.D_mono (Nat.le_add_right m k))
      exact ⟨(C.r_step _ z h).trans ih.1, (C.p_step _ z h).trans ih.2⟩
  rcases le_total n t with h | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    have := up k n ht
    rw [← hk] at this
    exact this
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    have := up k t (C.lt_D t)
    rw [← hk] at this
    exact ⟨this.1.symm, this.2.symm⟩

theorem poss_causal (z z' : C.Z) (t : ℕ) (h : ∀ i < t, C.moves z i = C.moves z' i) :
    C.poss z t = C.poss z' t := by
  refine (C.good t).causal t (C.lt_D t) _ _ fun i hi => ?_
  have hi' := hi.trans (C.lt_D t)
  rw [← (C.moves_poss_eq z t i hi').1, ← (C.moves_poss_eq z' t i hi').1]
  exact h i hi

theorem path (z : C.Z) (n : ℕ) : PathOK (4 * (C.S n).B) (C.moves z) (C.poss z) := by
  have H := (C.good n).path (C.ψ n z)
  have hr : ∀ t < 20 + 3 * (4 * (C.S n).B), C.moves z t = (C.S n).r t (C.ψ n z) := fun t ht =>
    (C.moves_poss_eq z n t (by simp only [Stage.D]; omega)).1
  have hp : ∀ t < 20 + 3 * (4 * (C.S n).B), C.poss z t = (C.S n).p t (C.ψ n z) := fun t ht =>
    (C.moves_poss_eq z n t (by simp only [Stage.D]; omega)).2
  refine ⟨fun i hi => ?_, fun i h1 h2 => ?_, le_trans H.repeats (le_of_eq ?_), fun k hk => ?_⟩
  · rw [hp i (by omega)]; exact H.seed i hi
  · rw [hp i (by omega), hr i (by omega)]; exact H.warm i h1 h2
  · refine congrArg card (filter_congr fun j hj => ?_)
    rw [mem_range] at hj
    rw [hr _ (by omega), hr _ (by omega)]
  · rw [hp (20 + 3 * k) (by omega), hr (20 + 3 * k) (by omega), hp (20 + 3 * k + 1) (by omega),
      hr (20 + 3 * k + 1) (by omega), hp (20 + 3 * k + 2) (by omega), hr (20 + 3 * k + 2) (by omega)]
    refine (H.triple k hk).imp_left fun h e he => ?_
    rw [hp _ (by omega), hr _ (by omega)]; exact h e he

theorem misses_le (z : C.Z) (T n : ℕ) (hT : T ≤ (C.S n).D) : misses (C.moves z) (C.poss z) T ≤
    ∑ k ∈ range n, if (C.S k).D < T ∧ (C.S k).abs (C.ψ k z) = false then 1 else 0 := by
  have h1 : misses (C.moves z) (C.poss z) T = (C.S n).mis T (C.ψ n z) := by
    rw [Stage.mis, min_eq_left hT, misses, misses]
    refine congrArg card (filter_congr fun i hi => ?_)
    rw [mem_range] at hi
    have := C.moves_poss_eq z n i (by omega)
    rw [this.1, this.2]
  rw [h1]
  clear h1 hT
  induction n with
  | zero =>
    rw [range_zero, sum_empty, Stage.mis]
    exact (misses_seed _ (by rw [C.D_zero]; omega) ((C.good 0).path (C.ψ 0 z))).le
  | succ n ih => rw [sum_range_succ]; exact (C.mis_step n z T).trans (Nat.add_le_add_right ih _)

/-- The rule: the position after the past `x`, read off any outcome with this past. -/
noncomputable def rule (x : List Bool) : Set.Icc (-1 : ℝ) 1 := by
  classical
  exact if h : ∃ z : C.Z, x = List.ofFn fun i : Fin x.length => C.moves z i then
    ⟨optSign (C.poss h.choose x.length), abs_le.1 (by
      cases C.poss h.choose x.length with
      | none => simp [optSign]
      | some b => exact (abs_sign b).le)⟩ else ⟨0, by simp⟩

theorem rule_eq (z : C.Z) (n : ℕ) :
    (C.rule (List.ofFn fun i : Fin n => C.moves z i) : ℝ) = optSign (C.poss z n) := by
  set x := List.ofFn fun i : Fin n => C.moves z i with hx
  have hl : x.length = n := by simp [hx]
  have h : ∃ z : C.Z, x = List.ofFn fun i : Fin x.length => C.moves z i := ⟨z, by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [hx]⟩
  rw [rule, dite_eq_left h]
  change optSign (C.poss h.choose x.length) = _
  have h2 := h.choose_spec
  refine (congrArg (fun k => optSign (C.poss h.choose k)) hl).trans (congrArg optSign ?_)
  refine C.poss_causal _ _ n fun i hi => ?_
  have h3 : x[i]'(by omega) = C.moves z i := by simp [hx]
  have h4 : x[i]'(by omega) = C.moves h.choose i := by
    conv_lhs => rw [List.getElem_of_eq h2]
    simp
  rw [← h3, ← h4]

/-- The first `n` moves as a list. -/
noncomputable def pre (z : C.Z) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => C.moves z i

theorem pre_length (z : C.Z) (n : ℕ) : (C.pre z n).length = n := by simp [pre]

theorem pre_take (z : C.Z) {n i : ℕ} (hi : i ≤ n) : (C.pre z n).take i = C.pre z i := by
  apply List.ext_getElem
  · simp [pre, hi]
  · intro j h1 h2; simp [pre]

theorem position_eq (z : C.Z) (n : ℕ) : ∀ t ≤ n,
    position C.rule (C.pre z n) t = dated (fun i => optSign (C.poss z i)) t := by
  intro t ht
  unfold position dated
  split_ifs with h
  · rfl
  · rw [C.pre_take z (by omega)]; exact C.rule_eq z _

theorem move_eq (z : C.Z) (n : ℕ) : ∀ t ≤ n,
    move (C.pre z n) t = dated (fun i => sign (C.moves z i)) t := by
  intro t ht
  rcases t with _ | t
  · simp [dated, move_zero]
  · rw [move_succ _ t (by rw [C.pre_length]; omega)]; simp [dated, pre]

theorem ruleGain_eq (c : ℝ) (z : C.Z) (n : ℕ) :
    ruleGain c C.rule (C.pre z n) = pathGain c (C.moves z) (C.poss z) n := by
  rw [ruleGain, C.pre_length, pathGain]
  exact netGain_congr c (C.position_eq z n) fun t _ => C.move_eq z n t

theorem tradingGap_eq (c : ℝ) (z : C.Z) (n : ℕ) :
    tradingGap c C.rule (C.pre z n) = pathGap c (C.moves z) (C.poss z) n := by
  rw [tradingGap, C.ruleGain_eq, clairvoyantGain, C.pre_length, pathGap]
  congr 1
  rw [pathGain]
  exact netGain_congr c (C.move_eq z n) fun t _ => C.move_eq z n t

theorem solvent {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) (z : C.Z) (n : ℕ) :
    0 ≤ ruleGain c C.rule (C.pre z n) ∧ (20 ≤ n → 3 ≤ ruleGain c C.rule (C.pre z n)) := by
  rw [C.ruleGain_eq]
  refine pathGain_solvent (C.path z n) hc.2 ?_
  have := C.lt_D n
  simp only [Stage.D] at this; omega

theorem gap_le {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) (z : C.Z) (T : ℕ) :
    tradingGap c C.rule (C.pre z T) ≤ 8 + 2 * c + 2 * (1 - 2 * c) *
      ∑ k ∈ range T, if (C.S k).D < T ∧ (C.S k).abs (C.ψ k z) = false then (1 : ℝ) else 0 := by
  rw [C.tradingGap_eq]
  have h0 := C.lt_D T
  refine (pathGap_le (C.path z T) hc.1 (by simp only [Stage.D] at h0; omega)).trans ?_
  have h1 : (misses (C.moves z) (C.poss z) T : ℝ) ≤
      ∑ k ∈ range T, if (C.S k).D < T ∧ (C.S k).abs (C.ψ k z) = false then (1 : ℝ) else 0 := by
    exact_mod_cast C.misses_le z T T h0.le
  have h2 : 0 ≤ 2 * (1 - 2 * c) := by linarith [hc.2]
  linarith [mul_le_mul_of_nonneg_left h1 h2]

/-! ## The law -/

instance : IsProbabilityMeasure C.μ := by
  have := C.neK
  unfold μ; infer_instance

theorem measurable_ψ (n : ℕ) : Measurable (C.ψ n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have h : Measurable fun q : (C.S n).Ω × Fin (C.K n) => (C.e n).symm q := .of_discrete
    exact h.comp (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

theorem measurable_moves : Measurable C.moves :=
  Measurable.of_eval fun t => Measurable.comp (g := (C.S t).r t) .of_discrete (C.measurable_ψ t)

theorem ψ_eq_iff (n : ℕ) : ∀ ω : (C.S n).Ω, ∃ (a : (C.S 0).Ω) (b : (n : ℕ) → Fin (C.K n)),
    ∀ z, C.ψ n z = ω ↔ z.1 = a ∧ ∀ i < n, z.2 i = b i := by
  induction n with
  | zero => exact fun ω => ⟨ω, fun i => ⟨0, C.K_pos i⟩, fun z => by simp [ψ]⟩
  | succ n ih =>
    intro ω
    obtain ⟨a, b, h⟩ := ih (C.e n ω).1
    refine ⟨a, Function.update b n (C.e n ω).2, fun z => ?_⟩
    rw [ψ, Equiv.symm_apply_eq, Prod.ext_iff]
    simp only
    rw [h z]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · rw [Function.update_of_ne h'.ne, h2 i h']
      · rw [Function.update_self, h3]
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun i hi => ?_⟩, ?_⟩
      · rw [h2 i (by omega), Function.update_of_ne hi.ne]
      · rw [h2 n (by omega), Function.update_self]

theorem card_eq (n : ℕ) : Fintype.card (C.S n).Ω = Fintype.card (C.S 0).Ω * ∏ i ∈ range n, C.K i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fintype.card_congr (C.e n), Fintype.card_prod, Fintype.card_fin, ih, prod_range_succ, mul_assoc]

/-- Needed to compute expectations on one stage. -/
theorem μ_ψ (n : ℕ) (ω : (C.S n).Ω) :
    C.μ (C.ψ n ⁻¹' {ω}) = (Fintype.card (C.S n).Ω : ENNReal)⁻¹ := by
  have := C.neK
  obtain ⟨a, b, h⟩ := C.ψ_eq_iff n ω
  have hs : C.ψ n ⁻¹' {ω} = ({a} : Set (C.S 0).Ω) ×ˢ
      Set.pi (range n : Set ℕ) fun i => ({b i} : Set (Fin (C.K i))) := by
    ext z
    rw [Set.mem_preimage, Set.mem_singleton_iff, h z]
    simp [Set.mem_pi]
  rw [hs, μ, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _,
    uniformOn_univ, Measure.count_singleton]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  rw [C.card_eq n, Nat.cast_mul, Nat.cast_prod]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.prod_ne_top fun i _ => ENNReal.natCast_ne_top _))
    (Or.inl (ENNReal.natCast_ne_top _))]
  congr 1
  exact (ENNReal.prod_inv_distrib fun i _ j _ _ => Or.inr (ENNReal.natCast_ne_top _)).symm

theorem integrable_ψ (n : ℕ) (f : (C.S n).Ω → ℝ) : Integrable (fun z => f (C.ψ n z)) C.μ := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := C.μ) (C.measurable_ψ n).aemeasurable).2 inferInstance
  exact Integrable.comp_measurable (f := C.ψ n) (g := f) Integrable.of_finite (C.measurable_ψ n)

theorem integral_ψ (n : ℕ) (f : (C.S n).Ω → ℝ) :
    ∫ z, f (C.ψ n z) ∂C.μ = (∑ ω, f ω) / Fintype.card (C.S n).Ω := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := C.μ) (C.measurable_ψ n).aemeasurable).2 inferInstance
  rw [← integral_map (C.measurable_ψ n).aemeasurable (f := f)
    Measurable.of_discrete.aestronglyMeasurable, integral_fintype Integrable.of_finite, sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [measureReal_def, Measure.map_apply (C.measurable_ψ n) (measurableSet_singleton ω), C.μ_ψ,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]

/-- The law of the infinite sequence of moves. -/
noncomputable def law : Measure (ℕ → Bool) := C.μ.map C.moves

theorem isFairLaw : IsFairLaw ρ C.law := by
  have hint : ∀ f : (ℕ → Bool) → ℝ, Measurable f → ∫ x, f x ∂C.law = ∫ z, f (C.moves z) ∂C.μ :=
    fun f hf => integral_map C.measurable_moves.aemeasurable hf.aestronglyMeasurable
  have hs : ∀ t : ℕ, Measurable fun x : ℕ → Bool => sign (x t) := fun t =>
    Measurable.comp (g := sign) .of_discrete (measurable_pi_apply t)
  have hcard : ∀ n, (0 : ℝ) < Fintype.card (C.S n).Ω := fun n => by exact_mod_cast Fintype.card_pos
  refine ⟨⟨(Measure.isProbabilityMeasure_map_iff C.measurable_moves.aemeasurable).2 inferInstance, fun s t hst => ?_⟩,
    fun t => ?_⟩
  · rw [hint (fun x => sign (x s) * sign (x t)) ((hs s).mul (hs t))]
    have h : ∀ z, sign (C.moves z s) * sign (C.moves z t) =
        sign ((C.S t).r s (C.ψ t z)) * sign ((C.S t).r t (C.ψ t z)) := fun z => by
      rw [(C.moves_poss_eq z t s (hst.trans (C.lt_D t))).1, moves]
    simp only [h]
    rw [C.integral_ψ t fun ω => sign ((C.S t).r s ω) * sign ((C.S t).r t ω), abs_div,
      abs_of_pos (hcard t), div_le_iff₀ (hcard t)]
    exact (C.fair t).2 s t hst (C.lt_D t)
  · rw [hint _ (hs t)]
    refine (C.integral_ψ t fun ω => sign ((C.S t).r t ω)).trans ?_
    rw [(C.fair t).1 t (C.lt_D t), zero_div]

theorem firstMoves_law (T : ℕ) : firstMoves T C.law = C.μ.map fun z (i : Fin T) => C.moves z i := by
  rw [firstMoves, law, Measure.map_map (by fun_prop) C.measurable_moves]; rfl

theorem measurable_first (T : ℕ) : Measurable fun z (i : Fin T) => C.moves z i :=
  Measurable.of_eval fun i => (measurable_pi_apply (i : ℕ)).comp C.measurable_moves

theorem exists_of_isSupported {x : List Bool} (h : IsSupported (firstMoves x.length C.law) x) :
    ∃ z, x = C.pre z x.length := by
  rw [IsSupported, C.firstMoves_law, Measure.map_apply (C.measurable_first _) .of_discrete] at h
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero h.ne'
  exact ⟨z, List.IsPrefix.eq_of_length hz (C.pre_length z _).symm⟩

/-- The part of the outcomes of the stage `n` that are not absorbed. -/
noncomputable def alive (n : ℕ) : ℝ :=
  (∑ ω : (C.S n).Ω, if (C.S n).abs ω = false then (1 : ℝ) else 0) / Fintype.card (C.S n).Ω

theorem expectedGap_le {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) (1 / 2)) (T : ℕ) :
    expectedGap c C.rule (firstMoves T C.law) ≤ 8 + 2 * c + 2 * (1 - 2 * c) *
      ∑ k ∈ range T, if (C.S k).D < T then C.alive k else 0 := by
  have h1 : expectedGap c C.rule (firstMoves T C.law) =
      ∫ z, tradingGap c C.rule (C.pre z T) ∂C.μ := by
    rw [expectedGap, C.firstMoves_law, integral_map (C.measurable_first T).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    rfl
  have h2 : ∀ z, C.pre z T = List.ofFn fun i : Fin T => (C.S T).r i (C.ψ T z) := fun z => by
    rw [pre]
    congr 1
    ext i
    rw [(C.moves_poss_eq z T i (i.2.trans (C.lt_D T))).1]
  have i1 : Integrable (fun z => tradingGap c C.rule (C.pre z T)) C.μ := by
    simp only [h2]
    exact C.integrable_ψ T fun ω => tradingGap c C.rule (List.ofFn fun i : Fin T => (C.S T).r i ω)
  have i2 : ∀ k ∈ range T, Integrable (fun z => if (C.S k).D < T ∧ (C.S k).abs (C.ψ k z) = false
      then (1 : ℝ) else 0) C.μ := fun k _ =>
    C.integrable_ψ k fun ω => if (C.S k).D < T ∧ (C.S k).abs ω = false then (1 : ℝ) else 0
  rw [h1]
  refine (integral_mono i1 ((integrable_const _).add ((integrable_finsetSum _ i2).const_mul _))
    fun z => C.gap_le hc z T).trans (le_of_eq ?_)
  refine (integral_add (integrable_const _) ((integrable_finsetSum _ i2).const_mul _)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ i2]
  simp only [integral_const, probReal_univ, one_smul]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [C.integral_ψ k fun ω => if (C.S k).D < T ∧ (C.S k).abs ω = false then (1 : ℝ) else 0]
  by_cases h : (C.S k).D < T
  · simp only [h, true_and, ite_true, alive]
  · simp only [h, false_and, ite_false, sum_const_zero, zero_div]

theorem sum_alive_le (z : C.Z) (T : ℕ) :
    ∑ k ∈ range T, (if (C.S k).D < T ∧ (C.S k).abs (C.ψ k z) = false then (1 : ℝ) else 0) ≤
      ((range T).filter fun k => (C.S k).D < T).card := by
  rw [← sum_boole]
  refine sum_le_sum fun k _ => ?_
  by_cases h : (C.S k).D < T
  · simp only [h, true_and, ite_true]; split_ifs <;> norm_num
  · simp [h]

end Chain

end PairwiseFairSolventTradingGapSynthesis
