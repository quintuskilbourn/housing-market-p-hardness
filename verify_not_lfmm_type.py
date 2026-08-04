"""THE COLLAPSE TEST — the one way this result could be self-refuting.

Zheng & Garg (OPODIS 2019, Thm 13) prove the housing-market core CC-hard by
compiling a graph G into a housing market: agent u ranks the houses of its
NEIGHBOURS above its own endowment. Those markets are LFMM-type, and LFMM is in
CC (Cook-Filmus-Le).

Logspace reductions compose, so if our compiled markets landed inside the image
of THAT construction, we would have a problem that is both in CC and P-hard,
forcing CC = P. Nobody believes CC = P, so such a collapse would mean our proof
is wrong -- not that we had proved something spectacular.

The image is characterised by SYMMETRY: in an edge-induced market, u ranks v
above its endowment exactly when v ranks u above its endowment, because both
facts come from the single edge (u,v). So the test is:

    is our "ranks above own endowment" relation symmetric?

If it is essentially asymmetric, our markets are outside that image and no
collapse is implied. Asymmetry is exactly what the housing-market setting buys:
the top-choice graph is FUNCTIONAL (out-degree 1) but has UNBOUNDED IN-DEGREE --
many agents may point at one house. That is the fanout which Anderson & Mayr
(1984) could not manufacture inside line graphs, and which led Cook-Filmus-Le to
record that they "conjectured that the problem is not P-complete" for LFMM.
"""
from __future__ import annotations

import random

from reduction import compile_or_not_dag


def above_endowment(prefs):
    """{(i, j)} : agent i ranks house j strictly above its own house i."""
    pairs = set()
    for i, row in enumerate(prefs):
        for house in row:
            if house == i:
                break
            pairs.add((i, house))
    return pairs


def random_circuit(rng, sources, gates):
    bits = [rng.random() < 0.5 for _ in range(sources)]
    out = []
    for j in range(gates):
        node = sources + j
        if rng.random() < 0.4:
            out.append(("not", rng.randrange(node)))
        else:
            out.append(("or", rng.randrange(node), rng.randrange(node)))
    return bits, out


def main() -> None:
    rng = random.Random(7)
    markets = total = asymmetric = 0
    worst_indegree = 0

    for _ in range(200):
        bits, gates = random_circuit(rng, rng.randint(1, 4), rng.randint(1, 12))
        prefs, _, _, _ = compile_or_not_dag(bits, gates)
        pairs = above_endowment(prefs)
        markets += 1

        for (i, j) in pairs:
            total += 1
            if (j, i) not in pairs:
                asymmetric += 1

        # in-degree of the top-choice graph: how many agents share a top choice
        counts = {}
        for row in prefs:
            counts[row[0]] = counts.get(row[0], 0) + 1
        worst_indegree = max(worst_indegree, max(counts.values()))

    print(f"compiled markets           : {markets}")
    print(f"above-endowment pairs      : {total}")
    print(f"ASYMMETRIC pairs           : {asymmetric}")
    print(f"symmetric pairs            : {total - asymmetric}")
    print(f"max top-choice in-degree   : {worst_indegree}  (edge-induced markets: <= 1 per edge)")
    print()
    if asymmetric > 0:
        print("VERDICT: OUTSIDE the LFMM-type image — no CC = P collapse is implied")
    else:
        print("VERDICT: *** INSIDE the LFMM-type image — THE PROOF WOULD BE WRONG ***")


if __name__ == "__main__":
    main()
