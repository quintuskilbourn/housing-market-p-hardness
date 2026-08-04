# Computing the strict core of a housing market is P-complete

**Result.** In a Shapley–Scarf housing market with strict preferences, deciding whether a
designated agent keeps its own house in the strict core allocation is **P-complete** under
logspace many-one reductions. Consequently Top Trading Cycles is **not computable in
polylogarithmic depth — not in NC — unless P = NC.**

Equivalently, and more informatively: the strict core is **CC-complete only if CC = P**, which
**separates it from stable marriage and from LFMM** — both CC-complete, both long treated as its
structural cousins. It gets there by manufacturing circuit fan-out inside a matching-flavoured
problem, which is precisely what [defeated the analogous attempt on LFMM](#why-ttc-escapes-cc-when-lfmm-does-not--the-fan-out-barrier)
and left that problem open since 1984.

This also answers a question posed explicitly by Zheng and Garg (OPODIS 2019), who proved the
problem CC-hard and asked whether it is CC-complete *"or can we show that it is P-complete?"*
Their CC-hardness is immediately derivable for this exact predicate, so the delta here is
precisely the **CC-hard → P-hard upgrade** — see [What is new here](#relation-to-prior-work).

**[→ Short paper: `paper.md`](paper.md)** (~2,000 words, self-contained, *entirely AI-written*) — also as
[`paper.pdf`](paper.pdf) and LaTeX source [`paper.tex`](paper.tex) (`pdflatex paper.tex`, no exotic packages).
**[→ The formal reduction, with full proofs: `PROOF.md`](PROOF.md)**

**Status (2026-08-04).** **The proof is now unconditional** — there is no Condition D and no
declared gap. The former OR-combiner gap is closed by **Lemma C** (an ordering-free
characterisation: σ is blocked iff its weak-improvement digraph has a cycle containing a strict
edge), the compiled-market invariants **E** and **H**, **Lemma 4′**, and a simultaneous induction
in Theorem 2. Logspace uniformity is now a proper lemma with the row-key function tabulated per
agent role and an explicit 22-counter budget, rather than an argument.

Supporting evidence: no counterexample in 16,245 independently compiled adversarial markets
(including full strict-core enumeration for n ≤ 7); the closure re-verified on 6,800 compiled
markets / 129,501 invariant checks / all four OR cases, 0 failures; the transducer agreeing with
the compiler on 12,583 table cells. The proof was authored by one model family and reviewed by
another, and every script here was re-run independently.

**Two things are still true and worth stating plainly.** Nothing is checked by a proof assistant
— the space bound in §5 is a proof about the algorithm, not a machine-checked bound. And a
[prior-work caveat](#relation-to-prior-work) applies to how narrowly the contribution should be
claimed. Feedback and refutation attempts welcome.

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
15,552,000 gadget configurations for the relevant interfaces — a figure from the larger search
harness, not reproducible from this repository. Since Circuit Value needs both
gates, the timing route is dead.

The fix is to encode the bit as **which house an agent receives**, not when it retires. A
received house is a branching, non-scalar outcome: an agent can end up with house X under one
input and house Y under another with no race being won.

- **Normalisation.** A one-agent relay adapter turns any TTC output into a clean "moved or
  kept" bit.
- **OR.** One new agent, wired against the two incoming relay rails (whose four agents are
  the shared fan-out pairs, not part of the combiner). When neither input has fired, a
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

**What is new here, stated narrowly.** Zheng–Garg's Theorem 13 proof already establishes the
bridge for *this exact predicate* — *"an edge e = (u,v) ∈ E is in M_lex if and only if agent a_u
and a_v switch houses with each other in the core"* — so "agent keeps its own house" ⟺ "vertex
unmatched in M_lex". Since VLFMM is CC-complete, **CC-hardness of the decision problem below is
immediately derivable from in-print results** (composing their bridge sentence with
CC-completeness of the vertex LFMM predicate — Cook, Lê & Ye, [arXiv:1106.4142](https://arxiv.org/abs/1106.4142), whose Corollary 14 also gives that CC is closed under complementation), though
the predicate-level statement appears verbatim nowhere. The contribution of this repository is
exactly the **CC-hard → P-hard upgrade**, and nothing more. That upgrade is not a routine strengthening: it cannot be obtained
by improving their reduction, because theirs reduces *from* the CC-complete LFMM and therefore
caps at CC-hardness unless CC = P. It requires changing the source problem to Circuit Value.

**Why P-hardness is the stronger statement.** CC ⊆ P, so P-hardness implies CC-hardness; the
converse fails unless CC = P. More practically: CC and NC are conjectured *incomparable*, so
CC-hardness alone does not yield "not in NC" — that needs the extra unproven assumption
CC ⊄ NC. P-hardness gives the standard conclusion directly. CC-hardness is also weaker than it
sounds, since **CCVP itself has a √n·polylog parallel algorithm** — a CC-complete problem can sit
well below linear depth.

**Independent corroboration.** J. H.-Y. Chiang, Damgård, Orlandi, M. Pancholi & Simkin, *Securely Computing
One-Sided Matching Markets*, FC 2025 ([ePrint 2024/1657](https://eprint.iacr.org/2024/1657)),
build TTC as an arithmetic circuit and achieve O(log n) multiplicative depth *per round*, but
their Theorem 3 gives total depth **O(n log n)** because *"the TTC algorithm requires n rounds of
cycle finding."* They do not parallelise across rounds. A serious circuit-complexity attack on
TTC hit exactly the linear-depth wall this theorem explains.

**Nothing contradicts it.** Garg's lattice-linear parallel algorithm (SSS 2021) is O(n log²n)
time with no NC claim; Garg & Streit's own 2024 taxonomy files housing allocation under P while
marking sibling problems NC.

## Why TTC escapes CC when LFMM does not — the fan-out barrier

LFMM and stable marriage — TTC's closest structural cousins, sequential-greedy in the same way —
are **CC-complete**, and Zheng–Garg reduce LFMM *into* TTC. Since CC ⊆ P, this result implies the
core is **not in CC unless CC = P**. So the result has to explain the difference. It does, and
this is the technical heart of the construction.

**LFMM P-completeness has been open since Anderson & Mayr (1984), and it is open for exactly one
reason: fan-out.** Cook, Filmus & Lê record the history (§1.2):

> "However, one problem resisted their analysis, lexicographically first maximal matching
> (LFMM)… While trying to adapt Cook's proof to the case of line graphs, **they encountered
> difficulties simulating fanout. They conjectured that the problem is not P-complete.**"

Greenlaw–Hoover–Ruzzo give the same diagnosis for the class: CC problems are believed not
P-complete *"because of the lack of fanout in comparator circuits."*

**Housing markets break that barrier.** A TTC top-choice graph is *functional* — every agent
points at exactly one house, so out-degree is 1 — but **in-degree is unbounded**: arbitrarily
many agents may point at the same house. A matching constrains both endpoints; TTC constrains
only one. That asymmetry is the fan-out that line graphs could not supply, and the per-edge relay
gadget is what converts it into circuit fan-out.

**This is also the one way the result could have been self-refuting**, so it is tested directly.
If the compiled markets landed inside the image of Zheng–Garg's edge-induced construction, they
would be both in CC and P-hard, forcing CC = P — which would mean the proof is wrong, not that
something spectacular had been proved. Edge-induced markets are *symmetric*: u ranks v above its
endowment exactly when v ranks u above its endowment, both facts coming from the single edge.
`verify_not_lfmm_type.py` measures that relation:

```
above-endowment pairs      : 13756
ASYMMETRIC pairs           : 8690      (63%)
max top-choice in-degree   : 2         (edge-induced markets: <= 1 per edge)

VERDICT: OUTSIDE the LFMM-type image — no CC = P collapse is implied
```

Independent support that the hardness lives in the iteration: Chiang et al. parallelise
cycle-finding *within* a round to O(log n) by repeated squaring, and still pay O(n log n) total (FC 2025 Thm 3 is an upper bound; no matching lower bound is claimed there).

## Scope — the **strict** core, and a naming collision

This concerns the **strict** core throughout. Two distinct reasons to be pedantic about the word:

1. For the **weak** core (no coalition can make *all* members strictly better off — a strictly
   larger set) the hardness does **not** transfer: measured directly, the decoded bit is not
   determined across the weak core of a compiled market.
2. Schlotter, Biró & Fleiner (*Math. of OR*, [doi:10.1287/moor.2023.0092](https://doi.org/10.1287/moor.2023.0092))
   prove that **Agent Trading in Core** is **NP-complete even for strict orders** — but for the
   **weak** core, and they explicitly note the corresponding strict-core problems are tractable.
   Their predicate is *"does there exist a core allocation in which agent a trades"*: existential
   over the core, and about trading rather than keeping. Adjacent enough to be confused with the
   problem here; dropping "strict" makes the two look like they contradict.

## Reproducing

```bash
python3 verify_reduction.py       # correctness: 400 random DAGs vs an independent TTC + evaluator
python3 verify_oblivious.py       # obliviousness + scale
python3 verify_sharing.py         # circuits-not-formulas: doubling DAG to depth 30
python3 verify_transducer.py      # logspace uniformity: transducer vs compiler, cell by cell
python3 verify_not_lfmm_type.py   # the collapse test: markets are not LFMM-type, so no CC = P
python3 verify_condition_d_closure.py  # the Condition D closure: characterisation + invariant E
```

`ttc.py` is the reference TTC implementation used as referee throughout (it is the file the
larger harness calls `weakcore.py`; some in-repo docstrings still use the old name). It was
validated against a brute-force strict-core computation before being trusted.

## Citation

If useful, please cite as a preprint-in-preparation and get in touch — I would rather hear about
an error now than later.
