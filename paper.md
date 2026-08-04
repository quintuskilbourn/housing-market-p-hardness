# ENTIRELY AI-WRITTEN — UNREFEREED

**This paper was written entirely by artificial intelligence. No human has verified its mathematics. Readers should treat every claim and proof as unrefereed.**

# Keeping One's House in the Strict Core Is P-Complete

## Abstract

Consider a Shapley–Scarf housing market with strict preferences. Given the market and a designated agent, we ask whether that agent receives its own endowed house in the strict-core allocation. This decision problem is P-complete under deterministic logspace many-one reductions. The reduction maps an OR/NOT Circuit Value instance to a market of linear size. A Boolean value is represented by whether a specified agent retains its house; a two-agent extension supplies independent uses of a value and negates it, while a one-agent extension implements OR. Correctness follows from an ordering-free characterization of the strict core and a simultaneous induction over the construction. The full definitions and proofs are in [PROOF.md](PROOF.md).

## The problem

A housing market has agents \(0,\ldots,n-1\), with agent \(i\) initially owning house \(i\), and a strict total preference order \(\succ_i\) over all houses. An allocation \(\sigma\) is a permutation. A coalition \(C\) blocks \(\sigma\) when it can permute the houses initially owned by its members so that every member is weakly better off than under \(\sigma\), and at least one member is strictly better off. The **strict core** is the set of allocations not blocked in this sense.

With strict preferences, the strict core is the singleton containing the allocation produced by Top Trading Cycles (TTC): among the remaining agents, each points to the owner of its most preferred remaining house; all directed cycles trade and leave; the process repeats. This paper studies

\[
\textsc{Own-House-Strict-Core}=\{(M,k):\sigma_M(k)=k\},
\]

where \(\sigma_M\) is the unique strict-core allocation. The adjective “strict” is part of the problem definition. The weak core uses a different blocking relation and may contain several allocations.

## The result

**Theorem.** \(\textsc{Own-House-Strict-Core}\) is P-complete under deterministic logspace many-one reductions, even when every preference list is a strict total order given explicitly.

Membership in P follows by running TTC. For hardness, reduce from Circuit Value for topologically ordered Boolean circuits over \(\{\lor,\neg\}\), a P-complete problem under logspace reductions. Given a circuit \(C\), an assignment \(b\), and a designated gate \(g^*\), the construction outputs a market \(M(C,b)\) and agent \(o(g^*)\) satisfying

\[
\sigma_{M(C,b)}(o(g^*))=o(g^*) \quad\Longleftrightarrow\quad g^*(b)=1.
\]

If \(S\) is the number of inputs, \(E\) the number of circuit edges, and \(G_\lor\) the number of OR gates, the market has exactly \(2S+2E+G_\lor\) agents.

Under a many-one reduction, one designated output instance must encode the yes/no answer; the reduction may not consult an oracle for its target. Here the designated agent is computable from the circuit description by counting earlier inputs, edges, and OR gates. P-hardness therefore applies to a single retention bit, not merely to producing the whole allocation. Since NC is closed under logspace reductions, an NC algorithm for that bit would place Circuit Value, and hence every problem in P, in NC.

The reduction uses a circuit DAG rather than expanding it into a formula. A node of fan-out \(d\) creates \(d\) separate two-agent pairs, so a previously computed value can be read by \(d\) later gates while its defining subcircuit occurs only once. This is why the market size is linear in the DAG representation. The basis \(\{\lor,\neg\}\) is functionally complete, and the standard constant-factor conversion to this basis is itself computable in logspace.

## The reduction

Write \(\beta_M(i)=1\) when agent \(i\) keeps house \(i\) in \(\sigma_M\). Each input bit uses two agents \(a_s,b_s\). For input 1 their within-pair orders are \(a_s\succ b_s\) for \(a_s\) and \(b_s\succ a_s\) for \(b_s\); for input 0 both rank the other house first. Each pair ranks its own two houses above every house in other input pairs. Thus \(\beta(a_s)\) equals the input bit. The initial market is the disjoint union of these pairs.

Every circuit edge receives its own pair of new agents. The following operation creates such a pair from a current market \(M\) and an agent \(o\) representing a previously computed value. Add agents \(p,q\). Keep \(o\)'s old order, followed by \(p,q\). In every other old row, insert \(p\) immediately above \(o\) and put \(q\) last. Give \(p\) the order

\[
o\succ q\succ p\succ\text{all other old houses},
\]

and give \(q\) the order \(p\succ q\succ\text{all old houses}\). The order of any unspecified suffix is increasing by agent index. The resulting allocation has

\[
\beta(q)=1-\beta_M(o),
\]

and preserves the retention status of every old agent. Repeating this operation once per outgoing circuit edge gives independent pairs without duplicating the subcircuit.

A NOT gate on an edge from \(u\) requires no new agent: if \((p,q)\) is the pair assigned to that edge, set \(o(\neg u)=q\). Since \(q\) retains its house exactly when \(o(u)\) does not, it represents the negated value.

For an OR gate with input-edge pairs \((p_1,q_1)\) and \((p_2,q_2)\), add one agent \(g\). Modify only the following old rows. In \(q_1\)'s row, move \(q_2\) immediately below \(p_1\), and put \(g\) last. In \(q_2\)'s row, insert \(g\) immediately below \(p_2\). Put \(g\) last in every other old row. Give \(g\) the order \(q_1\succ g\succ\) all other houses, and set \(o(u\lor v)=g\). If \(x_i=1-\beta(q_i)\), then the new strict-core allocation fixes \(g\) exactly when \(x_1\lor x_2=1\). When both inputs are zero, it instead assigns \(q_1\mapsto q_2\), \(q_2\mapsto g\), and \(g\mapsto q_1\). When either input is one, it fixes \(g\) and leaves the old allocation unchanged.

Process gates in topological order. For each node, first consume one previously created pair per incoming edge, apply the relevant gate rule, and then create one new pair per outgoing edge. No pair is used twice. The construction depends on the assignment only in the source pairs; all later preference orders depend only on circuit topology.

All displayed orders extend to strict total orders. Whenever an operation mentions an old row, houses not explicitly moved retain their relative order. New houses assigned to the bottom are placed in creation order. These conventions make the output a fully specified explicit market rather than a partial preference profile.

## Correctness

Four lemmas carry the proof. [PROOF.md](PROOF.md) gives the exact two-agent formula (Lemma 2), the cycle characterization (Lemma C), the OR lemma (Lemma 4′), the preservation lemma (Lemma E), and the simultaneous-induction proof (Theorem 2).

First, the two-agent operation has an exact allocation formula. Let \(c=\sigma_M^{-1}(o)\). If \(c=o\), all old assignments remain, while \(p\) and \(q\) exchange houses. If \(c\ne o\), only the path into house \(o\) changes: \(c\mapsto p\), \(p\mapsto o\), and \(q\mapsto q\). In both cases \(q\)'s retention bit is the complement of \(o\)'s old bit, and every old retention bit is preserved. A TTC round certificate proves both cases.

Second, an allocation \(\sigma\) is in the strict core exactly when the directed graph containing \(i\to j\) whenever agent \(i\) weakly prefers house \(j\) to \(\sigma(i)\) has no directed cycle containing a strict-preference edge. One direction turns such a cycle into a blocking coalition. For the other, decompose a blocking permutation into cycles and choose one containing a strict improvement.

Third, the OR operation is proved with this characterization. At every construction stage, each edge-pair not yet used satisfies two facts: no agent strictly prefers its second house \(q\) to its current assignment, and house \(q\) is held by \(q\) when the represented value is zero and by \(p\) when it is one. The two-agent operation establishes and preserves these facts. NOT merely selects \(q\). The OR operation removes its two input pairs from future use and preserves the facts for every remaining pair.

The first fact holds for a newly created pair because every old agent places its new second house last, while the two new agents receive houses they rank at least as highly. If an old assignment changes from \(o\) to \(p\), then \(p\) was inserted immediately above \(o\), so the set of old houses preferred to the assignment does not grow. The second fact is the exact two-case allocation formula. During an OR step, only the two used second houses and the new house can change holders; therefore the same statements remain true for every pair reserved for a later edge.

For OR, the two facts determine all incoming edges to \(q_1\) and \(q_2\) in the weak-improvement graph. Checking the four input combinations shows that no new cycle with a strict edge is created. In the zero-zero case, the only new cycle through the three modified agents is the all-equality cycle corresponding to \(q_1\mapsto q_2\mapsto g\mapsto q_1\). In the other three cases, \(g\) is fixed and every possible strict cycle would already have existed before the extension. The displayed allocations are therefore the strict-core allocations.

A simultaneous induction over topologically ordered gates now proves \(\beta(o(v))=\operatorname{val}(v)\) for every circuit node \(v\), together with the two facts needed by later OR gates. This yields the required equivalence for \(g^*\).

The repository's checks are evidence rather than proof. Re-running all six scripts on 4 August 2026 produced zero reported failures: the independent evaluator found zero node-level mismatches on 400 random OR/NOT DAGs, the four OR cases passed across 6,800 generated markets and 129,501 checks of the two maintained facts, and the indexed output procedure matched 12,583 preference-table entries. These tests do not replace the lemmas.

## Why the reduction is weak enough (logspace)

The construction cannot store the circuit, its edge queues, or the output market on a work tape. It instead rescans the read-only circuit and uses a fixed number of \(O(\log |C|)\)-bit counters. Counts of preceding edges and OR gates determine every created agent's index. The pair assigned to a gate input is recovered by counting earlier uses of the same predecessor.

To stream a final preference row, the transducer reconstructs that agent's birth order and scans the later row edits backward. Each edit is one of: append a house, insert a house immediately before another, or move a house immediately after another. This gives a logspace comparison procedure for any two houses. For candidate house \(h\), the transducer scans all houses and counts how many precede \(h\); the unique house with count \(r\) is output in position \(r\). Repeated rescanning costs polynomial time but only logarithmic space. [PROOF.md](PROOF.md), Lemmas 6–7 and Theorem 4, give the complete tables and a budget of 22 logarithmic counters. Thus the mapping is a logspace many-one reduction, not a polynomial-time reduction that could evaluate Circuit Value itself.

## Relation to prior work

Zheng and Garg, [*Parallel and Distributed Algorithms for the Housing Allocation Problem*](https://doi.org/10.4230/LIPIcs.OPODIS.2019.23), OPODIS 2019, LIPIcs 153, 23:1–23:16, prove in their LIPIcs Theorem 13 that computing the core is CC-hard by a logspace reduction from lexicographically first maximal matching. Their construction uses strict preferences. The proof states that an edge is in the lexicographically first maximal matching exactly when its endpoint agents exchange their houses. Consequently an agent keeps its house exactly when the corresponding vertex is unmatched. The vertex version asking whether a designated vertex is matched is CC-complete, and CC is closed under complement; see Cook, Lê, and Ye, [arXiv:1106.4142](https://arxiv.org/abs/1106.4142). Their results therefore already imply CC-hardness of this exact own-house predicate. The contribution here is the upgrade from CC-hardness to P-hardness.

The last sentence of Zheng and Garg's Section 5 asks whether the problem is CC-complete or P-complete. The theorem above selects the latter alternative unless CC=P. The LIPIcs numbering matters: the core-hardness result is Theorem 13 there, while the arXiv version numbers results differently.

Chiang, Damgård, Orlandi, Pancholi, and Simkin, [*Securely Computing One-Sided Matching Markets*](https://eprint.iacr.org/2024/1657), FC 2025, give an upper bound, not a lower bound. Their Theorem 3 implements TTC with total multiplicative depth \(O(n\log n)\), using \(O(\log n)\) depth for each of \(n\) cycle-finding rounds. This is consistent with P-completeness but does not prove it.

## What is not claimed

The theorem concerns only the **strict core**. It does not transfer to the weak core, whose blocking condition and set of allocations differ. It gives no unconditional circuit-depth lower bound and does not prove \(P\ne NC\); it implies only that a polylogarithmic-depth algorithm for this predicate would imply \(P=NC\). It does not claim that the entire allocation problem is complete under a function-class definition, although computing the full allocation is P-hard because it reveals the designated bit. Nothing in this paper or [PROOF.md](PROOF.md) has been machine-checked by a proof assistant. The computational checks reported above test implementations and finite instances only.
