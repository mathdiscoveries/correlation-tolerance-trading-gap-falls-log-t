# Target: the trading gap for signs whose pairs look fair up to a tolerance ρ

## Setting

Logarithms are base 2 unless marked ln. Fix a tolerance ρ ∈ [0,1].

- A **ρ-fair law** of length T (or infinite) is a probability law on sign sequences r_1, r_2, … ∈ {−1,+1} with E r_t = 0 for all t and |E r_s r_t| ≤ ρ for all s < t. The case ρ = 0 is a *pairwise-fair* law.
- A **rule** θ is a sequence θ_t ∈ [−1,1] in which θ_t is a function of (r_1,…,r_{t−1}) only, with θ_0 = 0. The rule may depend on the law, which the trader knows.
- For a cost c ∈ [0,1/2] the **net gain if liquidated at n** is
  P_n(θ) = Σ_{t=1}^n θ_t r_t − c( Σ_{t=1}^n |θ_t − θ_{t−1}| + |θ_n| ).
- θ is **solvent up to T** at cost c if P_n(θ) ≥ 0 for every n ≤ T on every prefix of positive probability.
- Q_n = P_n(r) is the same expression with θ_t replaced by r_t for t ≥ 1 (starting position 0). It is the clairvoyant sign benchmark.
- D_c(T;ρ) is the infimum of E[Q_T − P_T(θ)] over all ρ-fair laws of length T and all rules solvent up to T at cost c. D°_c(T;ρ) is the same infimum without the solvency requirement, so D°_c ≤ D_c.

**Iterated logarithm.** log*x is the least integer k ≥ 0 such that applying log₂ k times to x gives a number ≤ 1 (so log*x = 0 for x ≤ 1, log*2 = 1, log*4 = 2, log*16 = 3, log*65536 = 4).

**The rate function.** Put ℓ(x) = log₂log₂ max(x,2) ≥ 0. With 1/0 = ∞, put

- Δ(T,ρ) = max(0, log*T − log*(1/ρ)), and Δ(T,0) = 0;
- Λ(T,ρ) = ℓ(min(T, 1/ρ)) + (1−ρ) Δ(T,ρ).

## Theorem

For all integers T ≥ 2, all ρ ∈ [0,1] and all c ∈ [0,1/2],

  | D_c(T;ρ) − 2(1−2c) Λ(T,ρ) | ≤ 19.

More precisely:

**(a) Lower bound without solvency.** D°_c(T;ρ) ≥ 2(1−2c)(Λ(T,ρ) − 9.4). This holds for every law with |E r_s r_t| ≤ ρ for all s < t, even if the means are not zero.

**(b) Upper bound by one law and one rule.** For each ρ ∈ [0,1] there are one infinite ρ-fair law and one rule θ, both independent of T and of c, such that for every c ∈ [0,1/2]:

1. P_n(θ) ≥ 0 for all n ≥ 1 on every supported prefix, and P_n(θ) ≥ 3 there for all n ≥ 20;
2. Q_T − P_T(θ) ≤ 2(1−2c)( ℓ(min(T,1/ρ)) + Δ(T,ρ) ) + 17 for all T ≥ 2 on every supported prefix;
3. E[Q_T − P_T(θ)] ≤ 2(1−2c) Λ(T,ρ) + 19 for all T ≥ 2.

## Corollaries

**(C1) Any fixed tolerance replaces log log by log\*.** For fixed ρ ∈ (0,1],
 D_c(T;ρ) = 2(1−2c)(1−ρ) log*T + O_ρ(1), uniformly in c ∈ [0,1/2] and T ≥ 2.

**(C2) How much fairness the log log law needs.** Fix c ∈ [0,1/2) and any tolerances ρ_T ∈ [0,1]. Then
 D_c(T;ρ_T) = 2(1−2c) log₂log₂T + O(1) as T → ∞
if and only if there is δ > 0 with ρ_T ≤ T^{−δ} for all sufficiently large T.

**(C3) The exact case.** For ρ = 0 the theorem reads |D_c(T;0) − 2(1−2c) log₂log₂T| ≤ 19.
