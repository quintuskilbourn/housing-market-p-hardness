"""INDEPENDENT check that the logspace transducer emits exactly the compiled market.

This closes the last gap in the P-hardness claim. P-hardness under polynomial-time
reductions is vacuous for a problem in P, so the reduction must be logspace-computable.
`transducer.IndexedMarket` claims to answer "what is the p-th house of agent
i's preference list?" from read-only input tapes plus O(log n) counters, with no materialised
market.

Two things are checked here, independently of the fleet's own `check()`:
  1. AGREEMENT -- transducer output equals `compile_or_not_dag` on every (agent, position).
  2. NO MATERIALISATION -- the transducer object stores only the input tapes, so it cannot be
     secretly holding the market. Verified by inspecting its instance dict AFTER heavy use.

The space bound itself is a proof obligation about the algorithm, not something Python can
measure; what is checkable is that the implementation keeps no circuit-sized state and that
its answers are right. Both are checked.
"""
from __future__ import annotations

import random
import sys

from reduction import compile_or_not_dag  # noqa: E402
from transducer import IndexedMarket  # noqa: E402


def random_dag(rng, n_sources, n_gates):
    gates = []
    for idx in range(n_gates):
        avail = n_sources + idx
        if rng.random() < 0.35:
            gates.append(("not", rng.randrange(avail)))
        else:
            gates.append(("or", rng.randrange(avail), rng.randrange(avail)))
    return gates


def main() -> None:
    rng = random.Random(20260728)
    markets = cells = mismatches = 0
    worst_state = 0
    max_n = 0

    for _ in range(60):
        n_sources = rng.randint(1, 3)
        n_gates = rng.randint(1, 4)
        gates = random_dag(rng, n_sources, n_gates)
        bits = [rng.random() < 0.5 for _ in range(n_sources)]

        prefs, _go, _v, _s = compile_or_not_dag(bits, gates)
        market = IndexedMarket(bits, gates)
        n = len(prefs)
        max_n = max(max_n, n)

        if market.size != n:
            print(f"  SIZE MISMATCH transducer={market.size} compiler={n}")
            mismatches += 1
            continue

        markets += 1
        for agent in range(n):
            for position in range(n):
                cells += 1
                got = market.house(agent, position)
                want = prefs[agent][position]
                if got != want:
                    mismatches += 1
                    if mismatches <= 3:
                        print(f"  MISMATCH agent={agent} pos={position} "
                              f"transducer={got} compiler={want}")
                        print(f"    bits={bits} gates={gates}")

        # after answering n^2 queries, what does the object actually hold?
        stored = {k: v for k, v in vars(market).items()}
        extra = {k: type(v).__name__ for k, v in stored.items()
                 if k not in ("bits", "gates")}
        if extra:
            print(f"  MATERIALISATION: transducer stores {extra}")
            worst_state = max(worst_state, len(extra))

    print(f"\nmarkets checked      : {markets}  (largest {max_n} agents)")
    print(f"table cells compared : {cells}")
    print(f"mismatches           : {mismatches}")
    print(f"non-input state held : {worst_state} field(s) beyond bits/gates")
    ok = mismatches == 0 and worst_state == 0 and markets > 0
    print("\nVERDICT:", "TRANSDUCER AGREES WITH THE COMPILER AND HOLDS NO MARKET-SIZED STATE"
          if ok else "PROBLEM - see above")


if __name__ == "__main__":
    main()
