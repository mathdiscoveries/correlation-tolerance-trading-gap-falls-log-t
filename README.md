# Any fixed correlation tolerance cuts the pairwise-fair trading gap from log log T to log* T

A trader bets on `T` up/down moves `r_1, …, r_T ∈ {-1, +1}`. The trader knows their joint law, holds a position `θ_t ∈ [-1, 1]` that depends on earlier moves only, and pays a cost `c ∈ [0, 1/2]` per unit traded. Each move has mean 0, and any two moves have correlation at most `ρ` in absolute value. How close can the expected net gain come to that of perfect foresight?

**If all pairs are exactly uncorrelated, the least expected gap is `2(1-2c) log₂ log₂ T` up to 19. If correlations up to a fixed `ρ ∈ (0, 1]` are allowed, it falls to `2(1-2c)(1-ρ) log* T`, up to a bound that depends on `ρ`.** Here `log* x` counts how often one takes `log₂` to reach a number `≤ 1`.

## Results

A law is `ρ`-fair if `E r_t = 0` for all `t` and `|E r_s r_t| ≤ ρ` for all `s < t`. A rule is solvent if its net gain after liquidation is never negative on a prefix of positive probability. `D_c(T; ρ)` is the least expected gap between the net gain of the positions `r_t` and that of the rule, over all `ρ`-fair laws of length `T` and all solvent rules. Put

- `ℓ(x) = log₂ log₂ max(x, 2)`,
- `Δ(T, ρ) = max(0, log* T - log*(1/ρ))` for `ρ > 0`, and `Δ(T, 0) = 0`,
- `Λ(T, ρ) = ℓ(min(T, 1/ρ)) + (1-ρ) Δ(T, ρ)`, with `1/0 = ∞`.

| Theorem | Statement |
| --- | --- |
| `near_fair_crossover` | `\|D_c(T; ρ) - 2(1-2c) Λ(T, ρ)\| ≤ 19` for all integers `T ≥ 2`, `ρ ∈ [0, 1]`, `c ∈ [0, 1/2]` |
| `lower_bound` | In the same ranges, every rule, solvent or not, has expected gap at least `2(1-2c)(Λ(T, ρ) - 9.4)` under every law with `\|E r_s r_t\| ≤ ρ` for all `s < t`, even if the means are not 0 |
| `upper_bound` | For each `ρ ∈ [0, 1]`, one infinite `ρ`-fair law and one rule serve all `c ∈ [0, 1/2]` and all `T ≥ 2`. The rule is solvent, its net gain is at least 3 from date 20 on, its gap is at most `2(1-2c)(ℓ(min(T, 1/ρ)) + Δ(T, ρ)) + 17` on every prefix of length `T` of positive probability, and its expected gap is at most `2(1-2c) Λ(T, ρ) + 19` |
| `fixed_tolerance` | For fixed `ρ ∈ (0, 1]`, `D_c(T; ρ) = 2(1-2c)(1-ρ) log* T + O_ρ(1)`, uniformly in `T ≥ 2` and `c ∈ [0, 1/2]` |
| `logLog_law_iff` | For fixed `c ∈ [0, 1/2)` and tolerances `ρ_T ∈ [0, 1]`, `D_c(T; ρ_T) = 2(1-2c) log₂ log₂ T + O(1)` as `T → ∞` if and only if there is `δ > 0` with `ρ_T ≤ T^(-δ)` for all sufficiently large `T` |
| `exact_case` | `\|D_c(T; 0) - 2(1-2c) log₂ log₂ T\| ≤ 19` for all integers `T ≥ 2` and `c ∈ [0, 1/2]` |

Two more theorems support the definitions. `leastGap_isGLB` shows that `D_c(T; ρ)` and its version without solvency are true infima for `ρ ≥ 0` and `c ∈ [0, 1/2]`. `logStar_spec` shows that `log*` is well defined.

## Limits

- The error 19 is absolute and not optimized, so the estimate says something only for extremely long horizons. The main term has the factor `1-2c`, so near `c = 1/2` it can be smaller than the error.
- For `ρ > 0`, a part of the law is shown to exist by a counting argument and is not given by a formula.
- The factor `1-ρ` holds for the expected gap. The bound on every path does not have it.
- The case `ρ = 0` is an earlier result of the same author, proved again here because the new law starts from it.

## Lean package

Lean and Mathlib use `v4.35.0`. The default Lake targets are `PairwiseFairSolventTradingGapSynthesis`, `Challenge` and `Solution`. Build `PairwiseFairSolventTradingGapSynthesis.Verify` to print the axioms of the library theorems listed there, among them all 8 compared ones.

- [Challenge](./Challenge.lean) states the 8 compared theorems with placeholders. [Solution](./Solution.lean) imports the library, which proves all 8 statements listed in [comparator.json](./comparator.json) with the axioms `propext`, `Classical.choice` and `Quot.sound` only.
- [Defs](./PairwiseFairSolventTradingGapSynthesis/Defs.lean) has the definitions and [LogStar](./PairwiseFairSolventTradingGapSynthesis/LogStar.lean) the facts about `log*`.
- Lower bound: [Gain](./PairwiseFairSolventTradingGapSynthesis/Gain.lean), [SecondMoment](./PairwiseFairSolventTradingGapSynthesis/SecondMoment.lean), [Mistakes](./PairwiseFairSolventTradingGapSynthesis/Mistakes.lean), [FirstDeadlines](./PairwiseFairSolventTradingGapSynthesis/FirstDeadlines.lean), [TowerDeadlines](./PairwiseFairSolventTradingGapSynthesis/TowerDeadlines.lean) and [LowerBound](./PairwiseFairSolventTradingGapSynthesis/LowerBound.lean).
- Construction: [PathGain](./PairwiseFairSolventTradingGapSynthesis/PathGain.lean), [Epoch](./PairwiseFairSolventTradingGapSynthesis/Epoch.lean), [Hadamard](./PairwiseFairSolventTradingGapSynthesis/Hadamard.lean), [PhaseOne](./PairwiseFairSolventTradingGapSynthesis/PhaseOne.lean), [Chernoff](./PairwiseFairSolventTradingGapSynthesis/Chernoff.lean), [PhaseTwo](./PairwiseFairSolventTradingGapSynthesis/PhaseTwo.lean), [BaseStage](./PairwiseFairSolventTradingGapSynthesis/BaseStage.lean), [Parameters](./PairwiseFairSolventTradingGapSynthesis/Parameters.lean), [Limit](./PairwiseFairSolventTradingGapSynthesis/Limit.lean) and [UpperBound](./PairwiseFairSolventTradingGapSynthesis/UpperBound.lean).
- [Main](./PairwiseFairSolventTradingGapSynthesis/Main.lean) and [Corollaries](./PairwiseFairSolventTradingGapSynthesis/Corollaries.lean) prove the compared theorems other than `logStar_spec`.
- [Sanity](./PairwiseFairSolventTradingGapSynthesis/Sanity.lean) has a witness for the hypotheses of every compared theorem, and tests that hold and fail for every definition in the statements.
- The [proof guide](./sources/lean-proof.md) links each step of the [written proof](./sources/proof.md) of the [results](./sources/target.md) to the library.

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Released under the [Apache 2.0 license](./LICENSE).

## Related literature

None of these works states the results above. The [literature comparison](./sources/litsearch.md) says how each one differs.

- Dmytro Gavinsky and Pavel Pudlák, *On the Joint Entropy of d-Wise-Independent Variables* (`arXiv:1503.08154`)
- Itai Benjamini, Gady Kozma and Dan Romik, *Random walks with k-wise independent increments* (`arXiv:math/0405601`)
- László Babai, *Entropy Versus Pairwise Independence* (https://people.cs.uchicago.edu/~laci/papers/13augEntropy.pdf)
- Shaza Abdallah and David Wajc, *Price of Ignorance in Pairwise-Independent Prophet Inequalities* (`arXiv:2612.01408`)
- Nicolò Cesa-Bianchi and Gábor Lugosi, *On prediction of individual sequences* (`doi:10.1214/aos/1017939242`)
- Brandon Yates, *The largest joint tails of k-wise independent random variables, and sharp exponential moments from limited joint information* (`doi:10.5281/zenodo.25585707`)
- Changlong Wu, *Online Learning and Prediction with Eventual Almost Sure Guarantees* (https://scholarspace.manoa.hawaii.edu/items/c717c308-8119-438f-9398-e668a281a9b7)
- Changlong Wu and Narayana Santhanam, *Prediction with eventual almost sure guarantees* (`arXiv:2001.03710`)
- Elise Janvresse and Thierry De La Rue, *A Class of pairwise-independent Joinings* (`arXiv:0704.3358`), doi:10.1017/S0143385707000958

## Prior Work and Antecedents

- **Dmytro Gavinsky and Pavel Pudlák** (2016), *"On the Joint Entropy of d-Wise-Independent Variables"* (`https://arxiv.org/abs/1503.08154`) — Also in Commentationes Mathematicae Universitatis Carolinae 57(3), 2016, pages 333-343. Bounds on the entropy of exactly independent d-tuples. Background for the literature comparison in sources/litsearch.md.
- **Itai Benjamini, Gady Kozma, and Dan Romik**, *"Random walks with k-wise independent increments"* (`https://arxiv.org/abs/math/0405601`) — Partial sums of moves of which any k are independent. Background for the literature comparison in sources/litsearch.md.
- **László Babai** (2013), *"Entropy Versus Pairwise Independence"* (`https://people.cs.uchicago.edu/~laci/papers/13augEntropy.pdf`) — Preliminary version of 2013. Entropy bounds for families with small pair correlations. Background for the literature comparison in sources/litsearch.md.
- **Shaza Abdallah and David Wajc**, *"Price of Ignorance in Pairwise-Independent Prophet Inequalities"* (`https://arxiv.org/abs/2612.01408`) — A competitive ratio under pairwise independence. Background for the literature comparison in sources/litsearch.md.
- **Nicolò Cesa-Bianchi and Gábor Lugosi** (1999), *"On prediction of individual sequences"* (`doi:10.1214/aos/1017939242`) — Prediction with expert advice for arbitrary sequences. Background for the literature comparison in sources/litsearch.md.
- **Brandon Yates**, *"The largest joint tails of k-wise independent random variables, and sharp exponential moments from limited joint information"* (`doi:10.5281/zenodo.25585707`) — Joint tail bounds under limited independence. Background for the literature comparison in sources/litsearch.md.
- **Changlong Wu** (2021), *"Online Learning and Prediction with Eventual Almost Sure Guarantees"* (`https://scholarspace.manoa.hawaii.edu/items/c717c308-8119-438f-9398-e668a281a9b7`) — Dissertation, University of Hawaiʻi at Mānoa, 2021. Prediction with finitely many mistakes. Background for the literature comparison in sources/litsearch.md.
- **Changlong Wu and Narayana Santhanam**, *"Prediction with eventual almost sure guarantees"* (`https://arxiv.org/abs/2001.03710`) — Also at https://changlongwu1993.github.io/papers/eas_full.pdf. Prediction with finitely many errors. Background for the literature comparison in sources/litsearch.md.
- **Elise Janvresse and Thierry De La Rue** (2008), *"A Class of pairwise-independent Joinings"* (`https://arxiv.org/abs/0704.3358`) — Also in Ergodic Theory and Dynamical Systems 28(5), 2008, pages 1545-1557, doi:10.1017/S0143385707000958. Pairwise independence of copies of a stationary process. Background for the literature comparison in sources/litsearch.md.
- **James B. Robertson and James M. Womack** (1985), *"A pairwise independent stationary stochastic process"* (`doi:10.1016/0167-7152(85)90017-3`) — Stationary pairwise independent processes of signs. Known here from its zbMATH review only.
- **Ilias Diakonikolas, Vasilis Kontonis, Christos Tzamos, and Nikos Zarifis** (2023), *"Self-Directed Linear Classification"* (`https://arxiv.org/abs/2308.03142`) — A mistake bound of order d log log n for halfspaces when the learner chooses the order of the points.
- **Pramith Devulapalli and Steve Hanneke** (2024), *"The Dimension of Self-Directed Learning"* (`https://arxiv.org/abs/2402.13400`) — A dimension that equals the mistake bound when the learner chooses the order of the points.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
