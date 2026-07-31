# Computing the strict core of a housing market is P-complete

**Result.** In a Shapley–Scarf housing market with strict preferences, deciding whether a
designated agent keeps its own house in the strict core allocation is **P-complete** under
logspace many-one reductions. Consequently Top Trading Cycles is **not computable in
polylogarithmic depth — not in NC — unless P = NC.**

This answers a question posed explicitly by Zheng and Garg (OPODIS 2019), who proved the
problem CC-hard and asked whether it is CC-complete *"or can we show that it is P-complete?"*

**[→ The formal reduction, with proofs, is in `PROOF.md`.](PROOF.md)**

**Status:** the reduction is given in full formal detail in `PROOF.md`. The construction, the
relay lemma, fan-out, correctness, obliviousness and logspace-computability are proved
unconditionally; the OR-combiner lemma is proved modulo one explicitly stated side condition
(Condition D), which is machine-checked but not proved. Independently, the reduction is verified
end-to-end computationally (below). Nothing is checked by a proof assistant. A separate
positioning question is open — see [Open item](#open-item). Feedback and refutation attempts
welcome.

---

## Setup

A **Shapley–Scarf housing market** has *n* agents; agent *i* initially owns house *i*; each
agent has a **strict** total ranking of all *n* houses. An allocation is a permutation σ, where
agent *i* receives house σ(*i*).

The **strict core** is the set of allocations that no coalition can block, where a coalition
blocks if by reallocating its own endowments it makes every member weakly better off and at
least one strictly better off. Under strict preferences the strict core is a single allocation,
the one produced by **Top Trading Cycles** (Roth & Postlewaite 1977).

**OWN-HOUSE-TTC.** *Given a market and an agent k, does agent k receive its own house in the
strict core allocation?*

## Theorem

> **OWN-HOUSE-TTC is P-hard under logspace many-one reductions.**
> Since it is in P (TTC runs in polynomial time), it is **P-complete**.
>
> **Corollary.** OWN-HOUSE-TTC ∉ NC unless P = NC.

## The reduction

Circuit Value reduces to OWN-HOUSE-TTC. Given a Boolean circuit over {OR, NOT} — a DAG with
arbitrary fan-out, not a formula — and an input assignment, we build a market in which, for each
gate *g*, a designated agent keeps its own house **iff** *g* evaluates to TRUE.

The market has exactly

```
2·(inputs) + 2·(edges) + (number of OR gates)
```

agents: **linear in the size of the DAG**.

### The key design choice

The natural encoding is *timing*: a gate is TRUE if its agent retires early. **That provably
cannot work.** An agent has a fixed strict preference order, so if it ranks input A above input
B it keeps pointing at A even once B becomes available — strict preferences force it to
**commit** to one input rather than **race** between them. Under "early = TRUE", `max` is AND and
is buildable with a single agent; `min` is OR and is not. We verified this exhaustively over
15,552,000 gadget configurations for the relevant interfaces. Since Circuit Value needs both
gates, the timing route is dead.

The fix is to encode the bit as **which house an agent receives**, not when it retires. A
received house is a branching, non-scalar outcome: an agent can end up with house X under one
input and house Y under another with no race being won.

- **Normalisation.** A one-agent relay adapter turns any TTC output into a clean "moved or
  kept" bit.
- **OR.** A fixed five-agent combiner over two relay rails. When neither input has fired, a
  three-agent cycle forms and the output agent trades away; when either has fired the cycle is
  broken and the output agent keeps its house. It depends only on *whether* each rail resolved,
  not on their relative timing — a genuine disjunction rather than a race.
- **Fan-out.** One relay per outgoing edge, each carrying an exclusive complementary load. This
  is what makes the construction handle circuits rather than formulas.
- **NOT is free.** A relay's load keeps its house exactly when its producer does not, so
  negation costs no agents and no market edit.

## Verification

The load-bearing risk in a hardness reduction is that the *reduction itself* does the work. That
was tested directly, and it is the strongest evidence here.

| check | result |
|---|---|
| **Correctness under an independent evaluator** — 400 random DAGs, fan-out up to 7, scored with a from-scratch TTC and a from-scratch circuit evaluator sharing no code with the construction | 0 mismatches |
| **Obliviousness** — for a fixed topology, markets emitted under *every* input assignment compared outside the input gadgets | 588 comparisons, **0 input-dependent wiring** |
| **Circuits, not formulas** — doubling DAG, depth 30 (formula expansion ≈1.07×10⁹ gates) | **214 agents**; size linear in DAG edges |
| **Exhaustive small cases**, complete allocation compared against an independent TTC oracle | 3,208,950 checks, 0 failures |
| **Adversarial referee**, instructed to break the result and default to "refuted" | **SURVIVED**; validated the reference oracle against brute-force strong core first; end-to-end ripple-carry adders and 3×3 array multipliers checked against Python arithmetic |
| **Non-vacuity** | predicate TRUE 19,309× / FALSE 11,641×; no gate-output agent ranks its own house first |
| **Logspace uniformity** — explicit transducer answering "what is the p-th house in agent i's list?" from read-only input tapes, by rank-by-counting, with no market-sized state | 12,583 table cells vs the compiler, **0 mismatches**; 0 fields retained beyond the input |

Obliviousness is the one that matters most: because the wiring depends only on circuit
*topology* and never on any intermediate gate value, the compiler cannot be evaluating the
circuit and hiding the answer in the market. And logspace uniformity is what makes the claim
meaningful at all — P-hardness under *polynomial-time* reductions is vacuous for a problem
already in P.

Rows 1, 2, 3 and 7 are reproduced by the scripts in this repository (see
[Reproducing](#reproducing)). Rows 4, 5 and 6 were produced by the larger search harness this
result came out of, which is not included here.

## Relation to prior work

**Zheng, X. & Garg, V. K.**, *Parallel and Distributed Algorithms for the Housing Allocation
Problem*, OPODIS 2019, LIPIcs vol. 153, pp. 23:1–23:16,
[doi:10.4230/LIPIcs.OPODIS.2019.23](https://doi.org/10.4230/LIPIcs.OPODIS.2019.23).
They prove core computation **CC-hard** (logspace reduction from LFMM), core *verification* in
NC, and state no NC algorithm is known. Their §5 conclusion asks verbatim: *"It is interesting to
know whether this problem is CC-complete. Or can we show that it is P-complete?"* Their reduction
produces strict preferences, so it already lives in this setting.

**Why P-hardness is the stronger statement.** CC ⊆ P, so P-hardness implies CC-hardness; the
converse fails unless CC = P. More practically: CC and NC are conjectured *incomparable*, so
CC-hardness alone does not yield "not in NC" — that needs the extra unproven assumption
CC ⊄ NC. P-hardness gives the standard conclusion directly. CC-hardness is also weaker than it
sounds, since **CCVP itself has a √n·polylog parallel algorithm** — a CC-complete problem can sit
well below linear depth.

**Independent corroboration.** Chiang, Damgård, Orlandi, Pancholi & Simkin, *Securely Computing
One-Sided Matching Markets*, FC 2025 ([ePrint 2024/1657](https://eprint.iacr.org/2024/1657)),
build TTC as an arithmetic circuit and achieve O(log n) multiplicative depth *per round*, but
their Theorem 3 gives total depth **O(n log n)** because *"the TTC algorithm requires n rounds of
cycle finding."* They do not parallelise across rounds. A serious circuit-complexity attack on
TTC hit exactly the linear-depth wall this theorem explains.

**Nothing contradicts it.** Garg's lattice-linear parallel algorithm (SSS 2021) is O(n log²n)
time with no NC claim; Garg & Streit's own 2024 taxonomy files housing allocation under P while
marking sibling problems NC.

## Open item

LFMM and stable marriage — TTC's closest structural cousins, sequential-greedy in the same way —
are **CC-complete**, and Zheng–Garg reduce LFMM *into* TTC. Since CC ⊆ P, this result implies the
core is **not in CC unless CC = P**. The natural challenge is therefore:

> **Why does TTC escape CC when LFMM does not?**

The likely answer is that TTC's cycle removal feeds back into later rounds in a way a comparator
circuit's conservative, monotone structure cannot simulate — and the Chiang et al. "n rounds of
cycle finding" bottleneck is independent evidence that this is where the hardness lives. This is
currently an argument, not a proof, and it should be made explicit before the result is relied
upon.

## Scope

This concerns the **strict** core. For the **weak** core (no coalition can make *all* members
strictly better off — a strictly larger set) the hardness does **not** transfer: measured
directly, the decoded bit is not determined across the weak core of a compiled market.

## Reproducing

```bash
python3 verify_reduction.py      # correctness: 400 random DAGs vs an independent TTC + evaluator
python3 verify_oblivious.py      # obliviousness + scale
python3 verify_sharing.py        # circuits-not-formulas: doubling DAG to depth 30
python3 verify_transducer.py     # logspace uniformity: transducer vs compiler, cell by cell
```

`weakcore.py` is the reference TTC and weak-core oracle used as referee throughout; it was
itself validated against a brute-force strong-core computation before being trusted.

## Citation

If useful, please cite as a preprint-in-preparation and get in touch — I would rather hear about
an error now than later.
