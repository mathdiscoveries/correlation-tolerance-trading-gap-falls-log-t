# Proof

Notation is that of `target.md`. All logarithms are base 2 except ln. Write exp₂^{(j)} for the j-fold iterate of x ↦ 2^x. Two facts about log* are used throughout: it is nondecreasing, and log*(2^x) = 1 + log*x for x > 0.

For v = (v_1,…,v_T), v_0 = 0, let V(v) = Σ_{t≤T}|v_t − v_{t−1}| + |v_T|. V is a seminorm and P_T(v) = Σ v_t r_t − cV(v).

**Overview.** The gap is governed by the number of wrong sign predictions. Each mistake reveals information. While tolerances are not felt, after a prefix of probability about 2^-S a prescribed continuation of m dates without a mistake has conditional probability at most about 2^S/m; the proof bounds the expected shortfall of the number of mistakes below one per block of a doubly exponential schedule of dates (the first-phase estimate of the paper), and this gives log log. Once the known information exceeds about 2·log(1/ρ) bits, a fixed state of S bits supports about exp(ρ²2^S) nearly uncorrelated signs, so the schedule of dates grows as a tower; this gives log*. The factor 1−ρ appears because a set of paths of probability up to ρ can be made perfectly predictable for ever.

---

# Part (a): lower bound

Fix T ≥ 2 and a law on {±1}^T with |E r_s r_t| ≤ ρ for s ≠ t.

## Step 1. Reduction to mistakes

Let e_t = r_t − θ_t. As r_t = ±1 and |θ_t| ≤ 1, |e_t| = 1 − θ_t r_t. Also V(r) − V(θ) ≤ V(e) ≤ 2Σ|e_t|, because each |e_t| occurs in at most two terms of V(e). Hence on every path

 Q_T − P_T(θ) = Σ|e_t| − c(V(r) − V(θ)) ≥ (1−2c) Σ_{t≤T}|e_t|. (1)

Let μ_t = E[r_t | r_1,…,r_{t−1}], and let σ_t = +1 if μ_t ≥ 0 and −1 otherwise. Call t a *mistake* if r_t ≠ σ_t, and let M_n be the number of mistakes in {1,…,n}. Then E[|e_t| | past] = 1 − θ_tμ_t ≥ 1 − |μ_t| = 2P(r_t ≠ σ_t | past). So

 E[Q_T − P_T(θ)] ≥ 2(1−2c) E M_T. (2)

σ is deterministic. Hence a prefix (r_1,…,r_n) is determined by its set of mistake dates.

## Step 2. Two bounds on predictable events

**Lemma 1.** If r_t is constant on an event E for every t in a set W of m dates, then P(E) ≤ 1/m + ρ.

*Proof.* Let w_t be the constant values and f = Σ_{t∈W} w_t r_t. Then f² = m² on E, and E f² ≤ m + m(m−1)ρ ≤ m + m²ρ. So m²P(E) ≤ m + m²ρ. ∎

**Lemma 2.** Suppose E is a union of at most R disjoint events, on each of which all r_t, t ∈ W, are constant, |W| = m. Then P(E) ≤ 2^R/m + ρ.

*Proof.* Each t ∈ W defines a vector in {±1}^R, its values on the pieces. Some W′ ⊂ W with |W′| = m′ ≥ m/2^R consists of dates with the same vector. On E all r_t, t ∈ W′, are therefore equal to each other, so f = Σ_{t∈W′} r_t satisfies f² = m′² on E. As before P(E) ≤ 1/m′ + ρ. ∎

Lemma 1 costs a term ρ for each piece. Lemma 2 costs ρ only once, but needs m ≫ 2^R.

## Step 3. First phase

Let n_0 = 0 and n_i = 2^{3·2^{i−1}−1} for i ≥ 1 (4, 32, 2048, …). Summing exponents gives n_i = 2^{i+1}∏_{1≤l<i} n_l. Also n_i − n_{i−1} ≥ n_i/2. Let X = min(T, 1/ρ), and let a ≥ 0 be the largest index with n_a ≤ X (a = 0 if X < 4).

**Claim A.** E min(M_{n_a}, a) ≥ a − 12/7.

*Proof.* Let D_i = i − M_{n_i} for 0 ≤ i ≤ a; D_0 = 0. Fix an integer d ≥ 1 and let i be the first index with D_i ≥ d, if it exists. Then i ≥ d. All D_l are integers and d is an integer, so D_{i−1} < d means D_{i−1} ≤ d−1. From this and D_i ≥ d we get i−d ≤ M_{n_{i−1}} ≤ M_{n_i} ≤ i−d. So there are exactly i−d mistakes up to n_{i−1} and none in (n_{i−1}, n_i]. For 1 ≤ j ≤ i−d, the index l = j+d−1 ≤ i−1 has D_l ≤ d−1, so M_{n_l} ≥ j and the j-th mistake date is at most n_{j+d−1}. Therefore at most ∏_{l=d}^{i−1} n_l prefixes at time n_{i−1} are compatible with this event, and on each of them all signs with dates in (n_{i−1}, n_i] are determined. By Lemma 1,

 P(first index is i) ≤ ∏_{l=d}^{i−1} n_l · ( 1/(n_i − n_{i−1}) + ρ ).

Now ∏_{l=d}^{i−1} n_l = n_i 2^{−i−1}/∏_{1≤l<d} n_l ≤ n_i 2^{−i−1}4^{−(d−1)}, while 1/(n_i − n_{i−1}) ≤ 2/n_i and ρ ≤ 1/n_i (since n_i ≤ n_a ≤ 1/ρ). So the bound is at most (3/2)2^{−i}4^{1−d}. Summing over i ≥ d gives P(max_i D_i ≥ d) ≤ (3/2)8^{1−d}. As a − min(M_{n_a}, a) = max(D_a, 0) takes values in the nonnegative integers, its expectation is the sum of P(D_a ≥ d) over the integers d ≥ 1, which is at most Σ_{d≥1}(3/2)8^{1−d} = 12/7. ∎

By maximality X < n_{a+1}, so log X < 3·2^a and

 a ≥ ℓ(X) − log 3. (3)

(For X < 4 this holds since a = 0 and ℓ(X) < 1.)

If Δ(T,ρ) = 0, then (3), Claim A and (2) already give (a), since log 3 + 12/7 < 9.4. From now on let Δ(T,ρ) > 0. Then ρ > 0 and T > 1/ρ, so X = 1/ρ.

## Step 4. Second phase: tower deadlines

Let L_0 = 3·2^a and L_i = 2^{2L_{i−1}²+1} for i ≥ 1, and m_i = 2^{L_i}. These are integers, m_0 ≥ n_a, L_0 ≥ a+1, and L_i ≥ L_{i−1}+1, so

 L_{i−1} ≥ a + i for i ≥ 1. (4)

Let k ≥ 0 be the largest index with m_k ≤ T (k = 0 if m_0 > T). *Window* i is (m_{i−1}, m_i], 1 ≤ i ≤ k. Define

- A_i: no mistake in window i, and M_{m_{i−1}} ≤ L_{i−1};
- B_i: M_{m_{i−1}} > L_{i−1}.

**Claim B.** P(A_i) ≤ ρ + 2^{1−L_i/2}.

*Proof.* The number of subsets of {1,…,m_{i−1}} of size at most h = L_{i−1} is at most (m_{i−1}+1)^h ≤ m_{i−1}^{2h} = 2^{2L_{i−1}²}. So A_i is a union of at most R = 2^{2L_{i−1}²} = L_i/2 disjoint events (prefixes at time m_{i−1}, intersected with "no mistake in window i"). On each of them the signs in the window are determined. Lemma 2 with m = m_i − m_{i−1} ≥ m_i/2 gives P(A_i) ≤ 2^{L_i/2}·2/2^{L_i} + ρ. ∎

**Claim C.** On every path, M_T ≥ min(M_{n_a}, a) + Σ_{i=1}^k (1 − 1_{A_i}).

*Proof.* If no B_i occurs, every window without a mistake has A_i. The windows are disjoint and lie after n_a, so M_T ≥ M_{n_a} + Σ(1 − 1_{A_i}). Otherwise let i* be the last i with B_i. By (4), M_{m_{i*−1}} > L_{i*−1} ≥ a + i*. For i > i*, B_i fails, so window i contains a mistake unless A_i occurs. Hence M_T ≥ a + i* + Σ_{i>i*}(1 − 1_{A_i}), which is at least the right side. ∎

Since L_1 ≥ 2^{19}, Σ_i 2^{1−L_i/2} < 0.01. Claims A, B, C give

 E M_T ≥ a − 12/7 + (1−ρ)k − 0.01. (5)

**Claim D.** k ≥ log*T − log*(1/ρ) − 6.

*Proof.* Let v_i = 4L_i² + 5. Then 4L_i² = 2^{4L_{i−1}²+4}, so v_i = 2^{4L_{i−1}²+4} + 5 ≤ 2^{4L_{i−1}²+5} = 2^{v_{i−1}}. Hence T < m_{k+1} = 2^{L_{k+1}} ≤ 2^{v_{k+1}} ≤ exp₂^{(k+2)}(v_0), and log*T ≤ k + 2 + log*v_0.

It remains to show log*v_0 ≤ log*(1/ρ) + 4. Put x = 1/ρ ≥ 1. If a ≥ 1, then x ≥ n_a gives log x ≥ 3·2^{a−1} − 1, so L_0 ≤ 2 log x + 2; if a = 0, L_0 = 3. So L_0 ≤ 2 log x + 3 in all cases. Let y = 2^{2^x} ≥ 4. Then log x ≤ x ≤ 2^x = log y ≤ y/2, so L_0 ≤ y + 3 ≤ 2y and v_0 ≤ 16y² + 5 ≤ 2^5·y² ≤ 2^{y+5} ≤ 2^{2^y} (using y² ≤ 2^y and y + 5 ≤ 2^y for y ≥ 4). Thus v_0 ≤ exp₂^{(4)}(x). ∎

## Step 5. Conclusion of (a)

By (5), (3) and Claim D (and 0 ≤ 1−ρ ≤ 1),

 E M_T ≥ ℓ(1/ρ) − log 3 − 12/7 − 0.01 + (1−ρ)Δ − 6 ≥ Λ(T,ρ) − 9.4,

because log 3 + 12/7 + 6.01 < 9.31. With (2) this proves (a). Solvency and zero means were never used. Since 2·9.31 < 19, the lower half of the main inequality follows. ∎

---

# Part (b): the construction

The first phase is an exactly pairwise-fair law made of epochs. For ρ = 0 it runs for ever. For ρ > 0 it is stopped after I epochs, and a second phase follows.

**Patterns.** π_0 = (+,+,+), π_1 = (−,+,+), π_2 = (+,−,+), π_3 = (+,+,−). For nonnegative integers a,b let ⟨a,b⟩ = (−1)^{number of common 1-bits}; ⊕ is bitwise xor.

## Step 6. The first phase

**Random input.** Independent and uniform: u ∈ {0,1,2,3}, A ∈ {0,…,7}, q_1 ∈ {0,1}, z_1 ∈ {0,1,2,3}, and y_i ∈ {0,…,N_i−1} for i ≥ 1, with d_i = 2^{i−1}+1 and N_i = 2^{d_i}. Recursively q_{i+1} = y_i mod 2 and z_{i+1} = z_i + 2^{d_i}⌊y_i/2⌋. Since d_{i+1} = 2d_i − 1, z_i is uniform on {0,…,N_i−1}; its bits are those of z_1 and the non-lowest bits of y_1,…,y_{i−1}.

**Dates 1–8.** ⟨1,u⟩, ⟨2,u⟩, ⟨1,A⟩, ⟨2,A⟩, ⟨4,A⟩, ⟨1,z_1⟩, ⟨2,z_1⟩, (−1)^{q_1}⟨4,A⟩. Here θ = 0.

**Dates 9–20 (warm-up).** Triples j = 0,1,2,3, equal to ⟨j,A⟩⟨3,z_1⟩π_{u⊕j}. Here θ_t = r_t.

**Epoch i.** Blocks b = 0,…,N_i−1, each with triples j = 0,1,2,3 (12N_i dates). The carrier is w = (−1)^{q_i}⟨α,A⟩⟨b,z_i⟩, α = j if b = 0 and α = 4+j if b ≥ 1. The predicted class κ is u⊕j, except κ = 0 when u⊕j = 2 and G_b holds, where G_0 = {z_i = 0} and G_b = {y_i = b−1} for b ≥ 1. The true class κ* is κ, except κ* = 2 when u⊕j = 0 and y_i = b. The signs are wπ_{κ*} and θ is wπ_κ.

**Claim E.** The first-phase signs have mean 0 and are pairwise uncorrelated.

*Proof.* *Same triple.* The class u⊕j is uniform. The event {u⊕j = 0, y_i = b} turns class 0 into 2, and {u⊕j = 2}∩G_b turns class 2 into 0. They are disjoint and both have probability 1/(4N_i). So κ* is uniform. For a uniform class any two different entries of π_{κ*} have product +1 for two classes and −1 for two, and w² = 1. The warm-up triples have a uniform class too.

*Means and different triples.* View the input as independent fair bits and expand each sign in characters (products of (−1)^{bit} over a set of bits, the *mask*). Distinct characters are orthonormal, so it suffices that no mask is empty and that different triples (and seed dates) have disjoint sets of masks. The bits of u, of A, the q_l (l ≤ i), the bits of z_i and those of y_i are different bits. An entry of π_{κ*} depends only on (u, y_i) if b ≥ 1, and on (u, y_i, z_i) if b = 0. So each mask of a sign in triple (i,b,j) contains q_i, contains no q_l with l < i, has A-part α, and has z_i-part exactly b if b ≥ 1.

- Same epoch: if the A-parts differ, the masks differ. If they agree, either both blocks are 0 and the j's agree (same triple), or both b's are ≥ 1 with equal j, and then different b give different z_i-parts.
- Epochs l < i: one mask contains q_l and the other does not.
- Warm-up: masks have A-part j, z_1-part 3 and no q. Different j give different masks, and epoch-i masks contain q_i.
- Seeds: dates 1–7 have seven different one-bit masks, and date 8 has {q_1, top bit of A}. None has z_1-part 3. For i ≥ 2, q_i is a bit of y_{i−1}, so no seed mask contains it. For i = 1 only date 8 contains q_1; it has A-part 4 and z_1-part 0, while epoch-1 masks with A-part 4 have b ≥ 1 as z_1-part. ∎

**Claim F.** In the first phase θ_t is a function of r_1,…,r_{t−1}. Each epoch has exactly one mistake (date with 0 ≠ θ_t ≠ r_t). It is the middle date of a triple with κ = 0, and its block is y_i.

*Proof.* Dates 1–8 reveal u, A, z_1, q_1. Suppose q_i, z_i are known when epoch i starts. θ and r differ only where u⊕j = 0 and y_i = b, at the middle date, where wπ_0 was predicted and wπ_2 occurs; there is exactly one such triple. The predicted classes in block 0 depend on (u, z_i), and those in block b ≥ 1 on u and on whether the mistake was in block b−1. So they are known in time. After the epoch y_i is known, hence so are q_{i+1}, z_{i+1}. ∎

## Step 7. Parameters of the second phase (ρ > 0)

Let I be the least integer with I ≥ 3 and 2^I ≥ 4 log(1/ρ). Then

 I ≤ ℓ(1/ρ) + 3. (6)

(If I > 3 then 2^{I−1} < 4 log(1/ρ).) The first phase stops after epoch I. Its input is uniform on a set Ω_1 of size

 H_1 = 2^{8+Σ_{i≤I}d_i} = 2^{2^I+I+7}.

It ends at date D_1 = 20 + 12Σ_{i≤I}N_i. For j ≥ 1 put

 η_j = ρ2^{1−j}, p_j = ρ(1 − 2^{−j}), p_0 = 0, x_j = η_j²H_j, K_j = 2^{⌊x_j/64⌋},

where the state sizes H_j and the absorption probabilities π_j are defined recursively, with π_0 = 0:

 a_j = ⌊K_j (p_j − π_{j−1})/(1 − π_{j−1})⌋, π_j = π_{j−1} + (1 − π_{j−1})a_j/K_j, H_{j+1} = H_j(K_j − a_j).

By induction p_j − 1/K_j ≤ π_j ≤ p_j (note π_{j−1} ≤ p_{j−1} < p_j). Moreover a_j/K_j ≤ (p_j − π_{j−1})/(1 − π_{j−1}) ≤ p_j ≤ 1 − 2^{−j}, so H_{j+1} ≥ H_jK_j2^{−j}. Epoch j of the second phase will have 12K_j dates; let D_{j+1} = D_j + 12K_j.

**Claim G.** For all j ≥ 1:
 (i) x_j ≥ 2^{13+j} and x_{j+1} ≥ x_j2^{x_j/128};
 (ii) ⌊x_j/64⌋ ≥ log(1/ρ) + j, so 1/(2K_j) ≤ η_j;
 (iii) D_j ≤ K_j;
 (iv) K_j ≥ exp₂^{(j)}(1/ρ).

*Proof.* From ρ² ≥ 2^{−2^{I−1}} we get x_1 = ρ²H_1 ≥ 2^{2^{I−1}+I+7} ≥ 2^{14}. Next, x_{j+1} = (η_j²/4)H_{j+1} ≥ x_jK_j2^{−j−2} ≥ x_j2^{x_j/64−j−3}. If x_j ≥ 2^{13+j} then x_j/128 ≥ 2^{6+j} ≥ j+3, which gives the second part of (i), and then x_{j+1} ≥ 2^{14+j}. So (i) holds, and in particular x_{j+1} ≥ x_j + 320.

(ii) x_1/64 ≥ 2^{2^{I−1}+I+1}, an integer that is at least 2^{I−1} + I + 1 ≥ log(1/ρ) + 1. For the step, ⌊x_{j+1}/64⌋ ≥ ⌊x_j/64⌋ + 5. And 1/η_j = 2^{log(1/ρ)+j−1} ≤ K_j.

(iii) As N_i ≥ 2N_{i−1}, Σ_{i≤I}N_i ≤ 2N_I, so D_1 ≤ 20 + 48·2^{2^{I−1}} ≤ 2^{2^{I−1}+6} ≤ 2^{2^{2^{I−1}+I+1}} ≤ K_1. For the step, D_{j+1} ≤ 13K_j ≤ 2^{⌊x_j/64⌋+4} ≤ K_{j+1}.

(iv) Let v_j = x_j/128. Then v_1 ≥ 2^{2^{I−1}+I} ≥ 1/ρ and v_{j+1} ≥ v_j2^{v_j} ≥ 2^{v_j}. So v_j ≥ exp₂^{(j−1)}(1/ρ), and K_j ≥ 2^{2v_j−1} ≥ 2^{v_j}. ∎

## Step 8. The second phase

**States.** Write Ω_1 = {0,1,2,3} × {±1} × Ω′_1, where the first coordinate is u, the second is s := ⟨1,A⟩ = r_3, and Ω′_1 collects all other bits of the input. Take labels Y_1, Y_2, …, independent, with Y_j uniform on {0,…,K_j−1}, independent of the first-phase input. The path is *absorbed in epoch j* if it was not absorbed earlier and Y_j < a_j. Let Ω_{j+1} = Ω_j × {a_j,…,K_j−1}, and let ω_j be the input of the first phase together with Y_1,…,Y_{j−1}. Given that the path is not absorbed before epoch j, ω_j is uniform on Ω_j = {0,…,3}×{±1}×Ω′_j, with |Ω_j| = H_j, and Y_j is independent of ω_j. The probability of being absorbed before epoch j is π_{j−1}.

**Signs in epoch j.** There are K_j blocks b = 0,…,K_j−1, each with triples i = 0,1,2,3. Index triples by τ = (b,i).

- If the path was absorbed before epoch j, all 12K_j signs of the epoch equal s, and θ_t = s.
- Otherwise the signs of triple τ are W_τ(ω_j)π_{κ*}, where κ = u⊕i, and κ* = κ except that κ* = 2 when κ = 0 and Y_j = b. The rule plays W_τ(ω_j)π_κ. The carrier is W_τ(u,s,ω′) = s·g_τ(u,ω′), with fixed functions g_τ: {0,…,3}×Ω′_j → {±1} chosen in Claim H.

(A path absorbed in epoch j still plays the rest of epoch j as above; its signs are constant from epoch j+1 on.)

**Causality.** Before epoch j an unabsorbed ω_j is known, by Claim F and induction. In epoch j there is exactly one mistake on an unabsorbed path, at the middle of the triple with κ = 0 in block Y_j. It reveals Y_j, and hence whether the path is absorbed and, if not, ω_{j+1}. The predictions do not depend on Y_j. So θ_t is a function of r_1,…,r_{t−1}.

On an unabsorbed path, a sign with date t ≤ D_j is a function F_t(ω_j) of the state.

**Claim H.** The functions g_τ can be chosen so that, with ω uniform on Ω_j and for each value u_0 of u,
 |E[W_τW_{τ′} | u = u_0]| ≤ η_j for τ ≠ τ′, and |E[F_tW_τ | u = u_0]| ≤ η_j for t ≤ D_j and all τ.

*Proof.* The choice is made epoch by epoch, so the F_t are given. Choose all values g_τ(u_0,ω′) as independent fair signs. Given u = u_0, W_τW_{τ′} = g_τg_{τ′} averages to a mean of H_j/8 independent fair signs. And E[F_tW_τ | u = u_0] is the average over ω′ of g_τ(u_0,ω′)·½Σ_s sF_t(u_0,s,ω′), a mean of H_j/8 independent centred variables with values in [−1,1]. By Hoeffding's inequality each of these exceeds η_j in absolute value with probability at most 2exp(−η_j²H_j/16) = 2e^{−x_j/16}. There are at most 4·(4K_j)²/2 + 4·4K_j·D_j ≤ 48K_j² conditions, by Claim G(iii). So the failure probability is at most 96K_j²e^{−x_j/16} ≤ 96·2^{x_j/32}e^{−x_j/16} ≤ 96e^{−x_j/25} < 1, since (ln 2)/32 < 0.0217, 1/16 − 0.0217 > 1/25 and x_j ≥ 2^{14}. ∎

## Step 9. The law is ρ-fair

*Means.* The first phase has zero means (Claim E). In the second phase every sign is s times a function of variables independent of s: on absorbed paths it is s; otherwise it is s·g_τ(u,ω′)·(an entry of π_{κ*}), and κ* depends on (u,Y_j). Absorption depends only on the labels Y. The coordinate s is a fair sign independent of u, ω′ and the labels. So all means are 0.

*Pairs.* If both dates are in the first phase, the correlation is 0. Otherwise let the later date t′ be in epoch j of the second phase, and t < t′. On the event of absorption before epoch j, which has probability π_{j−1}, bound |r_tr_{t′}| by 1. On the complement there are three cases.

- *t and t′ in the same triple.* Without the change 0 → 2 the class is uniform and the mean product is 0. The change has conditional probability 1/(4K_j) and alters the product by at most 2. So |E[r_tr_{t′} | unabsorbed]| ≤ 1/(2K_j) ≤ η_j by Claim G(ii).
- *Different triples τ, τ′ of epoch j.* The product is W_τW_{τ′} times a function of (u,Y_j). As Y_j is independent of ω_j, averaging over Y_j first and then over ω_j given u gives absolute value at most max_{u_0}|E[W_τW_{τ′} | u = u_0]| ≤ η_j.
- *t ≤ D_j.* The product is F_t(ω_j)W_{τ′}(ω_j) times a function of (u,Y_j). In the same way it is at most η_j.

Hence |E r_tr_{t′}| ≤ π_{j−1} + η_j ≤ ρ(1 − 2^{−(j−1)}) + ρ2^{1−j} = ρ. The law is ρ-fair. ∎

## Step 10. Solvency and gain

P_n(θ) is nonincreasing in c, so take c = 1/2. For n ≤ 8, P_n = 0. For t ≥ 9, |θ_t| = 1. At t = 9 the increment of P is 1 − ½(1+1) = 0. For t ≥ 10 it is θ_tr_t − 1[θ_t ≠ θ_{t−1}], which is 0 or 1 at a date without mistake. At a second or third date of a triple that is predicted correctly and at which θ does not change, the increment is 1 (at a mistake with θ unchanged it is −1), so correctly predicted triples of class 0,1,2,3 collect 2,1,0,1 at their last two dates. The warm-up contains each class once and no mistake, so P_n ≥ 0 for n ≤ 20 and P_20 ≥ 4.

By Claim F and Step 8, every mistake after date 20 is the middle date of a triple on which θ is constant, and the other two dates of the triple are predicted correctly. The increment is −1 at the mistake and +1 at the next date. All other increments are ≥ 0, also on absorbed stretches. So P_n ≥ 4 for n ≥ 20 except at mistake dates, where P_n ≥ 3. This proves (b)1.

## Step 11. The gap in terms of mistakes

Let M be the number of mistakes up to T. For T ≤ 8, P_T(θ) = 0 and Q_T ≤ T ≤ 8. For T ≥ 9,

 Q_T − P_T(θ) ≤ 8 + 2c + 2(1−2c)M. (7)

Indeed |r_t − θ_t| is 1 for t ≤ 8, 2 at mistakes and 0 otherwise, so Σ|r_t − θ_t| = 8 + 2M. The increments at dates 1,…,9 contribute at least |r_1| = 1 to V(r) and exactly 1 to V(θ). For t ≥ 10 the increments of r and θ agree except at a mistake m and at m+1, where θ_{m−1} = θ_m = θ_{m+1} = r_{m−1} = r_{m+1} = −r_m; there r has increments 2, 2 and θ has 0, 0. Different mistakes lie in different triples. The terminal terms are equal. If T itself is a mistake, the second increment is missing. So V(r) − V(θ) ≥ 4M − 2, and (7) follows from Q_T − P_T(θ) = Σ|r_t − θ_t| − c(V(r) − V(θ)).

## Step 12. Counting mistakes

Let T ≥ 9. Let M′ and M″ be the numbers of mistakes up to T in the first and second phase.

**First phase:** M′ ≤ ℓ(min(T,1/ρ)) + 3. If M′ = i ≥ 3, epoch i has started, so T > 12N_{i−1} = 24·2^{2^{i−2}} and i < log log T + 2; and if M′ ≤ 2 then M′ ≤ ℓ(T)+2. Also M′ ≤ I ≤ ℓ(1/ρ) + 3 for ρ > 0, by (6).

**Second phase** (ρ > 0): Let J be the number of its epochs that have started by date T. Then

 J ≤ 1 + Δ(T,ρ), and J = 0 if T ≤ 1/ρ. (8)

If J ≥ 2, then T ≥ 12K_{J−1} ≥ exp₂^{(J−1)}(1/ρ) by Claim G(iv), so log*T ≥ J − 1 + log*(1/ρ). If J ≥ 1, then T > D_1 > 12N_I = 24·2^{2^{I−1}} ≥ 24ρ^{−2} > 1/ρ.

There is one mistake in an epoch if the path is unabsorbed before it, and none otherwise. So M″ ≤ J on every path.

**Pathwise bound.** M ≤ ℓ(min(T,1/ρ)) + Δ + 4, and (7) gives a gap of at most 2(1−2c)(ℓ(min(T,1/ρ)) + Δ) + 8 + 2c + 8(1−2c), which is at most 16 above the main term. For T ≤ 8 the gap is at most 8. This proves (b)2.

**Expected bound.** The calendar of epochs is deterministic, so J is. Using 1 − π_0 = 1 and π_{j−1} ≥ p_{j−1} − 1/K_{j−1} for j ≥ 2,

 E M″ ≤ Σ_{j=1}^J (1 − π_{j−1}) ≤ Σ_{j=1}^J (1 − ρ + ρ2^{1−j}) + Σ_{j≥1} 1/K_j ≤ (1−ρ)J + 2ρ + 0.01 ≤ (1−ρ)Δ + 2.01,

by (8), since (1−ρ) + 2ρ ≤ 2 and K_1 ≥ 2^{256}, K_{j+1} ≥ 32K_j. So E M ≤ Λ(T,ρ) + 5.01, and (7) gives

 E[Q_T − P_T(θ)] ≤ 2(1−2c)Λ(T,ρ) + 8 + 2c + 10.02(1−2c) ≤ 2(1−2c)Λ(T,ρ) + 19.

This proves (b)3. Restricting the infinite law to its first T signs gives D_c(T;ρ) ≤ 2(1−2c)Λ(T,ρ) + 19. Together with (a) the Theorem is proved. For ρ = 0 only the first phase is used. ∎

---

# Corollaries

**(C1)** For fixed ρ ∈ (0,1], ℓ(min(T,1/ρ)) ≤ ℓ(1/ρ) and 0 ≤ log*T − Δ(T,ρ) ≤ log*(1/ρ). So Λ(T,ρ) = (1−ρ)log*T + O_ρ(1). ∎

**(C3)** is the case ρ = 0, where Λ(T,0) = log log T.

**(C2)** By the Theorem and 1 − 2c > 0, the claim is that Λ(T,ρ_T) − log log T is bounded as T → ∞ iff ρ_T ≤ T^{−δ} for some δ > 0 and all large T.

*If.* We may take δ ≤ 1. For large T, min(T,1/ρ_T) ≥ T^δ ≥ 2, so Λ ≥ log log T − log(1/δ). For the upper bound, Λ ≤ log log T + 5: this is clear if ρ_T ≤ 1/T, since then Δ = 0. Otherwise apply (9) below with g ≥ 0.

*Only if.* If no δ works, there are T → ∞ along which log(1/ρ_T)/log T → 0. Put y = ℓ(1/ρ_T) and g = log log T − y; then g → ∞ along this sequence, also when 1/ρ_T < 2, where y = 0. Here ρ_T > 1/T, so Λ ≤ y + Δ.

*Bound on Δ.* Let T > 4, ρ_T > 1/T, and y, g as above, so g ≥ 0. We have log*T = 2 + log*(y+g). Also log*(1/ρ_T) = 2 + log*y if 1/ρ_T > 2, and log*(1/ρ_T) ≥ 0 = log*y if 1/ρ_T ≤ 2. So Δ ≤ 2 + log*(y+g) − log*y. With z = max(y,g) we have log*(y+g) ≤ log*(2z) ≤ 1 + log*z: for z ≥ 2 because 2z ≤ 2^z, for 1 < z < 2 because log*(2z) ≤ 2 = 1 + log*z, and for z ≤ 1 because log*(2z) ≤ 1. Also log*z ≤ log*y + log*g. Hence Δ ≤ 3 + log*g and

 Λ(T,ρ_T) ≤ y + Δ ≤ log log T − g + 3 + log*g. (9)

Since log*g ≤ g + 1 for g ≥ 0, (9) gives Λ ≤ log log T + 5, which completes the "if" part. And since g − log*g → ∞ as g → ∞, (9) gives Λ − log log T → −∞ along the sequence, which completes the "only if" part. ∎

---

# Remarks

1. *Relation to the exact case.* The first phase (Steps 3 and 6, ρ = 0) is the exact pairwise-fair law; it is included with full proof because the tolerance law starts from it. The new ingredients are Lemma 2 with the tower deadlines and the excess argument in Claim C, the near-orthogonal carriers of Step 8, and the gradual absorption that yields the sharp factor 1−ρ.
2. *Why Lemma 1 alone is not enough.* Summed over R atoms it gives Rρ + R/m, which is useless once R > 1/ρ. This is why log(1/ρ) marks the change of regime.
3. *What is not explicit.* The second-phase carriers are shown to exist by a counting argument. They can be fixed, for instance, as the lexicographically first valid choice.

# Machine checks (`verify.py`)

- Full enumeration of the first phase through epoch 3 (548 dates, 2^18 atoms): means, Gram matrix, causality, solvency, gain, and (7) at c = 0 and c = 1/2 (all quantities are affine in c). For Claim F the mistakes are counted separately in each epoch: on every atom there is exactly one at dates 21–68, one at dates 69–164, one at dates 165–548, and none before date 21.
- One second-phase epoch with ρ = 1/4 on the 2^13 states left by two exact epochs and K = 2^{⌊x/64⌋} = 256 blocks: all pair correlations of its 3236 dates, in exact integers.
- A scaled-down law with two absorbing epochs (212 dates, 2^15 atoms), fully enumerated: correlation bound, means, causality, solvency, gain, (7), and the mistake count, taken separately in each epoch (one if the path is unabsorbed before it, none otherwise).
- The arithmetic of Claims A, B, D, G on finite ranges, Lemma 2 on the enumerated law, and the pathwise inequality (1) on random cases.
- *Accuracy.* The checks on the enumerated signs (means, correlations, causality, accounts, mistake counts, Lemma 2), the inequalities between the deadlines n_i, the counting bound of Claim B, the tail bound Σ_i 2^{1−L_i/2} ≤ 4·2^{−2^{18}} < 0.01 used for (5), and the random cases of (1) are decided in integers or exact rationals. Floating-point logarithms decide the log* comparisons for Claim D, the union bound of Claim H in the instance with ρ = 1/4, part of the parameter inequalities of Step 7 at eight tolerances, and the comparison of the final constants with 19. These are numerical illustrations; the proof of those steps is the text above.

The block counts prescribed in Step 7 start at 2^{256} or more, so the full second phase cannot be enumerated. The theorem rests on the proof above.
