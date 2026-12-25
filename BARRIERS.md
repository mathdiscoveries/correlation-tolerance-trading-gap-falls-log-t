# Formalization status

All 8 compared theorems in `comparator.json` have proofs in the `PairwiseFairSolventTradingGapSynthesis` library. The library has no external hypotheses, no `sorry` and no `native_decide`. The axiom report in `PairwiseFairSolventTradingGapSynthesis/Verify.lean` for each compared library theorem lists only `propext`, `Classical.choice` and `Quot.sound`. The separate specification `Challenge.lean` contains placeholders.

| Compared theorem | Proof module | Library status |
| --- | --- | --- |
| `logStar_spec` | `PairwiseFairSolventTradingGapSynthesis/LogStar.lean` | Proved |
| `leastGap_isGLB` | `PairwiseFairSolventTradingGapSynthesis/Main.lean` | Proved |
| `near_fair_crossover` | `PairwiseFairSolventTradingGapSynthesis/Main.lean` | Proved |
| `lower_bound` | `PairwiseFairSolventTradingGapSynthesis/Main.lean` | Proved |
| `upper_bound` | `PairwiseFairSolventTradingGapSynthesis/Main.lean` | Proved |
| `exact_case` | `PairwiseFairSolventTradingGapSynthesis/Main.lean` | Proved |
| `fixed_tolerance` | `PairwiseFairSolventTradingGapSynthesis/Corollaries.lean` | Proved |
| `logLog_law_iff` | `PairwiseFairSolventTradingGapSynthesis/Corollaries.lean` | Proved |

Every claim of `sources/target.md` is covered. No part of the statement is left out.

Some steps of the written proof have another proof in Lean. `sources/lean-proof.md` lists them.
