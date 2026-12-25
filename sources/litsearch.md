# Search log

Claim: Any fixed correlation tolerance cuts the pairwise-fair trading gap from log log T to log* T

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T03:30:47Z | arxiv |  |  | all:"pairwise independent" AND (all:"trading" OR all:"transaction costs" OR all:"betting") | 2 | 2 | records/20261225T033047Z-arxiv-all-pairwise-independent-and-all-trading.json |
| 2026-12-25T03:31:01Z | hexagon |  |  | pairwise independent signs trading transaction costs clairvoyant betting | 0 | 0 | records/20261225T033101Z-hexagon-pairwise-independent-signs-trading-trans.json |
| 2026-12-25T03:31:06Z | datacite |  |  | Babai AND (conjecture OR pairwise independence) | 14 | 10 | records/20261225T033106Z-datacite-babai-and-conjecture-or-pairwise-indepen.json |
| 2026-12-25T03:31:10Z | oeis |  |  | pairwise independent binary sequences | 4 | 4 | records/20261225T033110Z-oeis-pairwise-independent-binary-sequences.json |
| 2026-12-25T03:31:16Z | scholar | pairwise-fair-solvent-trading-gap-synthesis | novelty | "pairwise independent" "sequential prediction" binary cumulative mistakes Bayes error |  | 3 | records/20261225T033116Z-scholar-pairwise-independent-sequential-predicti.json |
| 2026-12-25T03:31:20Z | core | pairwise-fair-solvent-trading-gap-synthesis | novelty | abstract:(almost AND orthogonal) binary codes prefix tree Hamming distance entropy | 0 | 0 | records/20261225T033120Z-core-almost-orthogonal-binary-codes-prefix-tr.json |
| 2026-12-25T03:31:34Z | datacite |  |  | titles.title:("pairwise independent" OR "pairwise independence" OR "pairwise fair") AND (prediction OR trading OR betting OR entropy) | 2 | 2 | records/20261225T033134Z-datacite-titles-title-pairwise-independent-or-pai.json |

## Candidates

| id | engine | source | title | relation | passage |
|---|---|---|---|---|---|
| C1 | web | https://arxiv.org/abs/1503.08154 | On the Joint Entropy of d-Wise-Independent Variables | relative | Abstract and §3, “tight lower bounds for the min-entropy (as well as the entropy)” for balanced exact independence. Atom mass bounds do not specify the errors along an ordered sequence. |
| C2 | web | https://arxiv.org/abs/math/0405601 | Random walks with k-wise independent increments | relative | Theorem 1, “Sn is bounded almost surely.” This controls unweighted partial sums under one infinite law, with no bound on predictable trading loss. |
| C3 | web | https://people.cs.uchicago.edu/~laci/papers/13augEntropy.pdf | Entropy Versus Pairwise Independence | relative | Props. 7.1–7.2, “H(X1 , . . . , Xn ) ≥ (c/2) log log n.” Here c=1−ρ>0 is separation, unrelated to fees. The upper construction uses a finite uniform sample space. Both results measure Shannon entropy. |
| C4 | web | https://doi.org/10.48550/arXiv.2612.01408 | Price of Ignorance in Pairwise-Independent Prophet Inequalities | relative | arXiv PDF Thm 3.16, “the price of ignorance of Π under pairwise independence is at most α.” Requires null-signal padding and a competitive ratio witness. Compares worst-case ratios, whereas the target minimizes an additive loss over laws. |
| C5 | web | https://doi.org/10.1214/aos/1017939242 | On prediction of individual sequences | relative | Crossref abstract, “as few mistakes as the best ‘expert’ in a fixed, possibly infinite, set of experts.” Minimax over arbitrary sequences against experts differs from optimizing a known constrained law against realized signs. |
| C6 | web | https://doi.org/10.5281/zenodo.25585707 | The largest joint tails of k-wise independent random variables, and sharp exponential moments from limited joint information | relative | Zenodo record 25585707, “A single coupling is constructed that attains this bound up to a constant factor for all thresholds at once”. Simultaneous exceedances and group count moments have no causal decision rule. |
| C7 | scholar | https://scholarspace.manoa.hawaii.edu/bitstreams/d20ffbd1-750c-4375-8485-3e7a6ec34b64/download | Online Learning and Prediction with Eventual Almost Sure Guarantees | relative | Scholar excerpt, “estimators that make only finitely many mistakes”. Qualitative eventual success does not quantify the minimum finite-horizon expected count under moment constraints. |
| C8 | web | https://changlongwu1993.github.io/papers/eas_full.pdf | Prediction with eventual almost sure guarantees | relative | Abstract, “only finitely many errors with probability 1”. Existence criteria for eventual success do not give this expectation or variation penalty. |
| C9 | datacite | https://arxiv.org/abs/0704.3358 | A Class of pairwise-independent Joinings | relative | DataCite abstract, “one coordinate is a continuous function of the two others.” Independence across copies of a stationary process differs from independence across dates. |

## Unavailable

## Not searched
- Unindexed seminar notes, private manuscripts and paywalled print monographs were outside this screen. The prediction article was assessed from its Crossref abstract because the publisher page returned no usable body. The Zenodo comparison uses the repository description. The Wu dissertation was screened via its Scholar excerpt. No independent private repository search was performed.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

A. Sequential prediction. Encode r as y=(1+r)/2 with unbiased bits and absolute centered pair moments at most ρ/4. On each past choose p=(1+θ)/2 in [0,1] knowing the distribution. Write V_n for total variation of a vector including both endpoint jumps to 1/2. Put L_n=Σ|p_t−y_t|+cV_n(p). Minimize E G_T over both source and forecasts where G_n=2(L_n−cV_n(y)). Require L_n≤n/2 on every positive mass prefix. The loss is linear prediction error with variation charged on probabilities.

B. Coding theory. Take weighted rows of a binary sign matrix (distinct length T outcomes with probability weights), balanced columns and pairwise weighted Hamming distances in [(1−ρ)/2,(1+ρ)/2]. In its ordered row trie label each internal node by a real a in [−1,1]. For branch signs x and traversed labels a define W as variation from zero back to zero. Minimize mean path cost G_T=Σ(1−a_t x_t)+c(W(a)−W(x)) over matrices, weights and labels, subject to S_n=Σa_t x_t−cW(a)≥0 on every supported prefix. In A the same S_n=n−2L_n.

Both formulations use T integer ≥2, 0≤ρ≤1, 0≤c≤1/2. Set H=log₂log₂ max(2,min(T,1/ρ)), J=max(0,log* T−log*(1/ρ)) with base two iteration to ≤1, 1/0 infinite and J=0 at zero tolerance. For F=H+(1−ρ)J, the minimum in the sense of infimum is within 19 of 2(1−2c)F. Even dropping balance and prefix constraints (retain raw sign moments, i.e. in A center at 1/2), E G_T≥2(1−2c)(F−9.4). For each ρ one consistent infinite source and labeling serves every T,c with S_n≥0 from n=1 and ≥3 from n=20, G_T≤2(1−2c)(H+J)+17 pathwise and E G_T≤2(1−2c)F+19.

### Search outcomes

- A on Scholar, `"pairwise independent" "sequential prediction" binary cumulative mistakes Bayes error` returned three. Wu concerns eventual success. The other results concerned urban mobility and sample complexity.
- B on CORE, `"almost orthogonal" binary codes prefix tree Hamming distance entropy` returned zero. CORE sent `abstract:(almost AND orthogonal) binary codes prefix tree Hamming distance entropy`.
- Supplemental web searches included B verbatim, `"pairwise correlation" "joint entropy" Babai balanced binary lower bound entropy almost independent`, `"pairwise independent" "mistakes" bit prediction betting pairwise independence predictable sequence`, `"Online Learning and Prediction with Eventual Almost Sure Guarantees" finitely many errors` and `"pairwise independent" "trading" arbitrage predictable random walks signs transaction costs`. These led back to Babai, eventual prediction and unrelated pairs trading.

## Statement comparison

The six supplied links were opened before discovery searches. Direct retrieval of the Chicago PDF, arXiv 2612.01408, Crossref metadata for 10.1214/aos/1017939242 and Zenodo record 25585707 supplied material where the initial browser responses lacked text.

Babai allows unbalanced signs in Proposition 7.2 and only needs the upper pair bound. At ρ=1 its positive separation hypothesis fails. Even where applicable, Shannon's chain rule sums binary entropy at each split, while the unconstrained zero-fee prediction objective charges twice the smaller conditional branch probability in expectation. These loss functions differ especially on rare branches. Proposition 7.1 gives finite low-entropy families for each fixed positive tolerance, without the ordered prefix guarantees. Neither entropy result supplies the log-star coefficient or a uniform additive error.

In Price of Ignorance, Definition 3.13 permits action after observation. Theorem 3.16 assumes a bounded finite-support witness and null-signal padding, and 3.19 additionally concerns random order. The target fixes chronological order and unit payoffs and acts before each sign. Even with a timing adjustment the ratio conclusion does not estimate this infimum. None of the screened results supplies the 9.4 lower allowance, the 17 pathwise and 19 mean allowances, the wealth floor from time 20, or an equivalent result yielding the tolerance criterion. This is a literature comparison only.
