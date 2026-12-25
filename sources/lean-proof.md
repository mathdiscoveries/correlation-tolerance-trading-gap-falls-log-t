# Proof guide: from `sources/proof.md` to the Lean library

This table goes through `proof.md` from start to end. All names are in the namespace `PairwiseFairSolventTradingGapSynthesis`, and the file is in the folder of the same name. "Proved" means that the named theorems prove the step. "Replaced" means that Lean reaches the later steps by another route or proves another form, which the last column describes. Dates are counted from 0 in the library and from 1 in the written proof and in the compared theorems.

## Facts used throughout

| Written step | Status | Lean | What Lean proves |
| --- | --- | --- | --- |
| log\* is nondecreasing, and log\*(2^x) = 1 + log\*x for x > 0 | proved | `logStar_mono`, `logStar_two_rpow`, `logStar_two_rpow_le` (`LogStar.lean`) | Both facts as written. The third theorem is log\*(2^x) ≤ log\*x + 1 for all real x. |
| V is a seminorm | replaced | `gap_ge_errors_aux` (`Gain.lean`) | The seminorm is not stated. An induction on the liquidation date uses the triangle inequality at each date. |

## Part (a): the lower bound

| Written step | Status | Lean | What Lean proves |
| --- | --- | --- | --- |
| Step 1, inequality (1) | proved | `gap_ge_errors`, `tradingGap_ge` (`Gain.lean`) | For every c ≥ 0, every rule and every finite list of moves, the gap is at least (1 − 2c) Σ(1 − θ_t r_t). |
| Step 1, the best guess and inequality (2) | replaced | `two_mul_pr_missed_le`, `sum_card_missSet` (`Mistakes.lean`), last part of `lower_bound_law` (`LowerBound.lean`) | The conditional mean μ_t is replaced by the unnormalized sum `drift`, which has the same sign. At each date, twice the probability of a mistake is at most the expected loss of any position in [−1, 1] that depends on the past only. |
| Step 1, a prefix is determined by its mistakes | proved | `bits_eq_of_missSet_eq` (`Mistakes.lean`) | Two outcomes with the same mistakes before n have the same moves before n. |
| Lemma 1 | proved | `second_moment_le`, `pr_le_of_sq`, `pr_le_of_constant` (`SecondMoment.lean`) | The bound 1/m + ρ, for finite probability weights and a nonempty set of m dates. |
| Lemma 2 | proved | `pr_le_of_pieces` (`SecondMoment.lean`) | The bound 2^R/m + ρ, for a nonempty set of m dates. The pieces are the level sets of a function with at most R values on the event. |
| Step 3, the deadlines n_i, their product formula, n_i − n_{i−1} ≥ n_i/2 | proved | `deadline_prod`, `two_mul_deadline_le`, `deadline_window` (`FirstDeadlines.lean`) | As written. |
| Claim A | proved, one inner step replaced | `exists_tuple`, `pr_firstDeficit_le`, `pr_deficit_le`, `expected_mistakes_first` (`FirstDeadlines.lean`) | E min(M_{n_a}, a) ≥ a − 12/7 if n_a ≤ T and n_a ρ ≤ 1. The inner tail bound (3/2)8^{1−d} is stated for the deficit at the last deadline n_a, not for the maximum of the deficits. |
| Inequality (3) | replaced | `logb_two_three`, `logLog_le_of_lt_deadline`, `exists_deadline` (`LowerBound.lean`) | a ≥ ℓ(X) − 5/3 in place of a ≥ ℓ(X) − log₂ 3, from log₂ 3 ≤ 5/3. |
| Step 3, the separate case Δ = 0 | replaced | `expected_mistakes_tower` (`TowerDeadlines.lean`), `rate_le_expected_mistakes` (`LowerBound.lean`) | There is no such case. For ρ = 0 Lean uses k = 0 windows, and for ρ > 0 one argument covers every Δ. |
| Step 4, the numbers L_i and inequality (4) | proved | `towerExp_ge`, `towerExp_lt` (`TowerDeadlines.lean`) | a + 1 + i ≤ L_i for all i ≥ 0, which is (4). |
| Claim B | replaced | `card_smallSets_le`, `towerExp_one_ge`, `pr_quietWindow_le` (`TowerDeadlines.lean`) | The same argument, but the weaker bound ρ + 2·2^{−(i+10)} for the window i = 0, 1, 2, … in place of ρ + 2^{1−L/2}. |
| Claim C | proved | `mistakes_ge` (`TowerDeadlines.lean`) | As written, by induction on the number of windows in place of the last i with B_i. |
| Inequality (5) | proved | `expected_mistakes_tower` (`TowerDeadlines.lean`), `exists_window` (`LowerBound.lean`) | As written, if n_a ≤ T, n_a ρ ≤ 1, and k = 0 or m_k ≤ T. |
| Claim D | proved | `tower_step`, `logStar_tower`, `logStar_tower_zero`, `window_count` (`LowerBound.lean`) | log\*T ≤ k + 6 + log\*x if T < m_{k+1}, x ≥ 1 and n_a ≤ x. It is used with x = 1/ρ. |
| Step 5 and Part (a) | proved | `rate_le_expected_mistakes`, `weighted_of_pairsWithin`, `lower_bound_law` (`LowerBound.lean`), `lower_bound` (`Main.lean`) | As written. The constant is 5/3 + 12/7 + 0.01 + 6 < 9.4. |

## Part (b): the construction

| Written step | Status | Lean | What Lean proves |
| --- | --- | --- | --- |
| Patterns, ⟨a, b⟩ and u ⊕ j | replaced | `pat` (`Epoch.lean`), `h8`, `h8_orthogonal` (`PhaseOne.lean`), `exists_isHadamard` (`Hadamard.lean`) | The patterns are the same. The characters on the three bits A are a table with orthogonal rows. The characters in z are the rows of any sign matrix of size 2^k with orthogonal rows and a constant row 0. The class of a triple is u + j modulo 4 in place of u ⊕ j. |
| Step 6, random input and the recursion for q and z | replaced | `Coord`, `PhaseOne` (`PhaseOne.lean`), `First` (`Parameters.lean`) | After each epoch the state has uniform coordinates (u, A, q, z), with the same block counts N_i = 2·2^{2^{i−1}}. The bits of z are not tracked. |
| Step 6, dates 1–20 | proved | `base_good`, `base_fair`, `base_phaseOne` (`BaseStage.lean`) | The first 20 dates, with u + j modulo 4 as the class. The finite facts are decided by the Lean kernel on the 256 outcomes. |
| Claim E | replaced | `sum_cls`, `sum_pat_pair`, `PhaseOne.step` (`PhaseOne.lean`) | The means are 0 and the pairs are uncorrelated after every epoch. Sums over one coordinate at a time replace the comparison of masks. |
| Claim F | replaced | `Epoch.pos_ne_move`, `Epoch.move_middle`, `Stage.Good.next`, `Stage.next_mis` (`Epoch.lean`) | The positions depend on the past only, and the past reveals the state of an outcome that is not absorbed. In an epoch a wrong position occurs at one determined date at most. That it does occur is not stated, because the bounds do not need it. |
| Step 7, the length I of the first phase and inequality (6) | proved | `exists_phase_length` (`UpperBound.lean`) | For ρ > 0 there is i ≥ 1 with ρ·2^{2^i} ≥ 1 and i ≤ ℓ(1/ρ) + 1. The first phase has I = i + 2 epochs. |
| Step 7, H_1 and D_1 | proved, D_1 as a bound | `First.step`, `First.toSecond` (`Parameters.lean`) | After n epochs there are 2^{2^n+n+7} outcomes and at most 2^{2^n+6} dates. |
| Step 7, the numbers K_j, a_j, π_j | replaced | `tower`, `Second`, `exists_absorb` (`Parameters.lean`) | The block counts are K_1 = 2^{2^{2^{I−1}}} and K_{j+1} = 2^{K_j}, in place of 2^{⌊x_j/64⌋}. The numbers a_j have the same formula. After j epochs the absorbed part lies between ρ − (9/8)2^{−j} and ρ(1 − 2^{−j}). |
| Claim G | replaced | `tower_ge`, `tower_ge_add`, `First.toSecond`, `Second.step` (`Parameters.lean`), `logStar_tower_ge` (`UpperBound.lean`) | For the simpler counts: x_j ≥ 64 log₂ K_j, 1/(2K_j) ≤ η_j, D_j ≤ K_j, and log\*(1/ρ) + j ≤ log\*(log₂ K_{j+1}) for j ≥ 0. |
| Step 8, states and signs | replaced | `Epoch.move`, `Epoch.pos`, `Stage.next` (`Epoch.lean`), `PhaseTwo` (`PhaseTwo.lean`) | Absorbed outcomes stay in the sample space with a flag, and the map `flip` changes s. The signs and positions are as written, with u + j modulo 4 as the class. |
| Step 8, causality | proved | `Stage.Good.next` (`Epoch.lean`) | As in Claim F, for both phases at once. |
| Claim H | replaced | `sum_exp_signs_le`, `exists_signs` (`Chernoff.lean`), `exists_carrier`, `exists_carriers` (`PhaseTwo.lean`), `carrier_condition` (`Parameters.lean`) | The carriers are chosen one after the other, each nearly orthogonal to all earlier moves and carriers, in place of one random choice of all of them. The bound η_j given u is the same. Hoeffding's inequality is proved by counting signs. |
| Step 9 | proved | `card_absorbed`, `unabsorbed_bound`, `PhaseTwo.step` (`PhaseTwo.lean`) | After every epoch of the second phase the means are 0 and the pairs are at most ρ in absolute value. |
| The infinite law and the rule | replaced | `exists_chain` (`UpperBound.lean`), `Chain.μ_ψ`, `Chain.poss_causal`, `Chain.rule_eq`, `Chain.isFairLaw`, `Chain.firstMoves_law` (`Limit.lean`) | The written proof uses the infinite law without comment. Lean defines it as the image of an infinite product of uniform labels, and shows that the outcome of every stage is uniform and that one rule on finite lists gives all positions. |
| Step 10 | replaced | `pathGain_warm`, `pathGain_triples`, `pathGain_solvent` (`PathGain.lean`), `Chain.solvent` (`Limit.lean`) | The same bounds 0 and 3, proved for all c ≤ 1/2 on a path and for c ∈ [0, 1/2] for the law, without the reduction to c = 1/2. |
| Step 11, inequality (7) | proved | `pathGap_triples`, `pathGap_le` (`PathGain.lean`), `Chain.gap_le` (`Limit.lean`) | Inequality (7) at every date, by a recursion in the date in place of the comparison of V(r) with V(θ). |
| Step 12, first phase | proved | `le_logLog`, `Chain.first_index_le`, `exists_good_chain` (`UpperBound.lean`) | The bound ℓ(min(T, 1/ρ)) + 3 on the started epochs of the first phase is a step inside the proof of `exists_good_chain`. |
| Step 12, second phase, inequality (8) | replaced | `exists_good_chain` (`UpperBound.lean`) | The bound J ≤ 1 + Δ(T, ρ) is a step inside the proof of `exists_good_chain`. The addition "J = 0 if T ≤ 1/ρ" is not stated, because the bounds do not need it. |
| Step 12, pathwise bound | proved | `Chain.misses_le` (`Limit.lean`), `exists_good_chain` (`UpperBound.lean`), `upper_bound` (`Main.lean`) | At most ℓ(min(T, 1/ρ)) + Δ(T, ρ) + 4 mistakes, and the bound (b)2 for T ≥ 2. |
| Step 12, expected bound | proved | `Chain.expectedGap_le` (`Limit.lean`), `exists_good_chain` (`UpperBound.lean`), `upper_bound` (`Main.lean`) | The constant 41/8 replaces 5.01, and (b)3 follows for T ≥ 2. |
| Restriction to the first T signs and the end of the proof | proved | `IsFairLaw.first`, `IsSupported.at_length`, `near_fair_crossover` (`Main.lean`) | As written. |

## Corollaries

| Written step | Status | Lean | What Lean proves |
| --- | --- | --- | --- |
| (C1) | proved | `fixed_tolerance` (`Corollaries.lean`) | With the constant 19 + 2(ℓ(1/ρ) + log\*(1/ρ)). |
| (C3) | proved | `logLog_eq`, `exact_case` (`Main.lean`) | As written. |
| (C2), bound on Δ and inequality (9) | replaced | `logStar_two_mul_le`, `logStar_add_le`, `logStar_le_half`, `rate_le_mean` (`Corollaries.lean`) | Λ(T, ρ) ≤ (log₂log₂T + ℓ(1/ρ))/2 + 6 for T > 2 and ρ > 1/T. It comes from log\*g ≤ g/2 + 3 for g ≥ 0 and is used in place of (9). |
| (C2), "if" | proved | `rate_eq_of_le`, `logLog_rpow`, `logLog_law_iff` (`Corollaries.lean`) | As written, with the new form of (9). |
| (C2), "only if" | replaced | `logLog_law_iff` (`Corollaries.lean`) | A direct argument with δ = 2^{−B}, where B depends on the constant C and on c, in place of a sequence of horizons. |

## Statements without a separate step in `proof.md`

`logStar_spec` (`LogStar.lean`) proves that the definition of log\* makes sense and gives the values listed in `target.md`. `leastGap_isGLB` (`Main.lean`) proves for ρ ≥ 0 and c ∈ [0, 1/2] that both infima are greatest lower bounds of nonempty sets, that they are at least 0, and that D°_c ≤ D_c.

The three remarks at the end of `proof.md` are comments, and no Lean theorem states them. The finite machine checks listed there are not used in the Lean proof.
