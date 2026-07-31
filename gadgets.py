"""Cycle 115: a reusable two-house relay adapter for a TTC output predicate.

Let ``o`` be an output agent of an arbitrary strict housing market and encode

    x = [TTC(o) = o].

Add a relay agent/house ``r`` and a load agent/house ``g``.  In every old row
except row ``o``, insert ``r`` immediately before house ``o``; append the two
new houses to row ``o``.  Give the new agents the fixed rows

    r: o > g > r > old houses other than o
    g: r > g > old houses.

The claimed exact contract, where ``c`` is the old recipient of house ``o``,
is:

* if x=0, the old o-cycle is subdivided by c -> r -> o, so r receives o,
  c receives r, and g receives g;
* if x=1, o keeps o, then r and g swap, so r receives g and g receives r.

Every other old agent receives exactly its old TTC house.  Thus the adapter
both preserves the normalized output predicate and exposes a fresh two-house
rail.  The proof is the edge-subdivision argument described in ``main``'s
output and in the cycle log; this script stress-tests its exact allocation
claim and checks every produced TTC allocation with the unchanged weak-core
oracle.
"""
from __future__ import annotations

import argparse
import random
from collections import Counter
from collections.abc import Iterable, Sequence

# Two adversarial market families used by this module's self-test.
def stair_pairs(n: int) -> list[list[int]]:
    """Clean extremal family for the top-choice SCC recursion (route R3).

    ``scc_recursive`` (search/exp3_scc_depth.py) runs for EXACTLY ``ceil(n/2)``
    iterations on ``stair_pairs(n)`` -- the maximum possible (the universal upper
    bound is ``ceil(n/2)``; proof in notes/LOG.md).  Verified weak-core and exact
    for n=2..60.

    Construction.  Agent ``j = 2m`` or ``2m+1`` ranks, most-preferred first:
      * the smaller even houses ``0,2,...,2m-2`` (increasing),
      * its PARTNER (``2m+1`` if ``j`` even, ``2m`` if odd), when it exists,
      * a CONNECTOR ``n-1`` (unless already listed or equal to ``j``), which is a
        covet back-edge kept below the top so it never alters the top-cycle but
        keeps the covet digraph strongly connected at every level,
      * every remaining house (own house included), increasing.

    At recursion level ``k`` the survivors are ``{2k,...,n-1}``; house ``2k`` is the
    top choice of every larger agent, agents ``2k`` and ``2k+1`` top-choose each
    other (the unique TTC cycle), so exactly that pair retires and the residual is
    the same structure one stair higher.
    """
    if n < 2:
        raise ValueError("stair_pairs requires n >= 2")
    prefs: list[list[int]] = []
    for j in range(n):
        m = j // 2
        smaller_evens = [2 * t for t in range(m)]
        partner = (2 * m + 1) if j % 2 == 0 else (2 * m)
        head = smaller_evens + ([partner] if partner < n else [])
        connector = [n - 1] if (n - 1) not in head and (n - 1) != j else []
        prefix = head + connector
        rest = [h for h in range(n) if h not in prefix]
        prefs.append(prefix + rest)
    return prefs


def persistent_pair_market(n: int) -> list[list[int]]:
    """A market forcing identity-safe TTC to execute ``n - 1`` rounds.

    Agents ``0, ..., n-3`` become singleton top cycles in that order.  The last
    two agents always prefer each other's house to their own, so identity
    completion retains their directed 2-cycle until TTC trades the pair in the
    final round.
    """
    if n < 2:
        raise ValueError("persistent_pair_market requires n >= 2")

    prefs: list[list[int]] = []
    for i in range(n - 2):
        prefs.append(list(range(i + 1)) + list(range(i + 1, n)))

    a, b = n - 2, n - 1
    prefix = list(range(n - 2))
    prefs.append(prefix + [b, a])
    prefs.append(prefix + [a, b])
    return prefs

# BASE_ROWS: the 5-agent OR combiner core, found by exhaustive gadget search.
BASE_ROWS = (
    (1, 0, 4, 2, 3),
    (0, 4, 1, 2, 3),
    (4, 3, 0, 2, 1),
    (1, 4, 2, 3, 0),
    (0, 3, 4, 2, 1),
    (2, 0, 4, 3, 1),
    (2, 3, 0, 4, 1),
    (3, 0, 1, 2, 4),
    (3, 4, 0, 2, 1),
)
from ttc import (
    all_markets,
    in_weak_core,
    rank_matrix,
    random_market,
    ttc,
)


def relay_adapter(
    prefs: Sequence[Sequence[int]], output: int
) -> tuple[tuple[int, ...], ...]:
    """Attach the fixed relay/load contract to output agent ``output``."""
    n = len(prefs)
    relay = n
    load = n + 1
    rows: list[tuple[int, ...]] = []
    for agent, old_row_seq in enumerate(prefs):
        old_row = tuple(old_row_seq)
        if agent == output:
            rows.append(old_row + (relay, load))
            continue
        extended: list[int] = []
        for house in old_row:
            if house == output:
                extended.append(relay)
            extended.append(house)
        extended.append(load)
        rows.append(tuple(extended))
    rows.append(
        (output, load, relay)
        + tuple(house for house in range(n) if house != output)
    )
    rows.append((relay, load) + tuple(range(n)))
    return tuple(rows)


def expected_allocation(
    old_sigma: Sequence[int], output: int
) -> tuple[int, ...]:
    """The exact allocation asserted by the relay contract."""
    n = len(old_sigma)
    relay = n
    load = n + 1
    consumer = old_sigma.index(output)
    result = list(old_sigma)
    if consumer == output:
        result.extend((load, relay))
    else:
        result[consumer] = relay
        result.extend((output, load))
    return tuple(result)


def check_case(
    prefs: Sequence[Sequence[int]],
    output: int,
    counts: Counter[str],
    label: str,
) -> None:
    old_sigma = ttc(prefs)
    adapted = relay_adapter(prefs, output)
    actual = ttc(adapted)
    expected = expected_allocation(old_sigma, output)
    counts["contracts"] += 1
    counts["true_cases"] += old_sigma[output] == output
    counts["false_cases"] += old_sigma[output] != output
    if actual != expected:
        counts["contract_failures"] += 1
        raise AssertionError(
            f"relay contract failed label={label} output={output} "
            f"prefs={prefs} old_sigma={old_sigma} "
            f"actual={actual} expected={expected}"
        )
    if (actual[output] == output) != (old_sigma[output] == output):
        counts["predicate_failures"] += 1
        raise AssertionError(
            f"output predicate changed label={label} output={output}"
        )
    if not in_weak_core(rank_matrix(adapted), actual):
        counts["oracle_failures"] += 1
        raise AssertionError(
            f"TTC failed weak-core oracle label={label} output={output}"
        )


def exhaustive(max_n: int, counts: Counter[str]) -> None:
    for n in range(1, max_n + 1):
        before = counts["contracts"]
        for market_index, prefs in enumerate(all_markets(n)):
            for output in range(n):
                check_case(
                    prefs,
                    output,
                    counts,
                    f"exhaustive-n{n}-market{market_index}",
                )
        print(
            f"EXHAUSTIVE n={n} contracts={counts['contracts'] - before}",
            flush=True,
        )


def random_cases(
    samples_per_n: int, max_n: int, seed: int, counts: Counter[str]
) -> None:
    rng = random.Random(seed)
    for n in range(5, max_n + 1):
        before = counts["contracts"]
        for sample in range(samples_per_n):
            prefs = random_market(n, rng)
            output = rng.randrange(n)
            check_case(
                prefs, output, counts, f"random-n{n}-sample{sample}"
            )
        print(
            f"RANDOM n={n} contracts={counts['contracts'] - before}",
            flush=True,
        )


def common_order_cases(
    sizes: Iterable[int], counts: Counter[str]
) -> None:
    for n in sizes:
        orders = (
            tuple(range(n)),
            tuple(reversed(range(n))),
            tuple(range(1, n)) + (0,),
        )
        for order_index, order in enumerate(orders):
            prefs = (order,) * n
            for output in (0, n // 2, n - 1):
                check_case(
                    prefs,
                    output,
                    counts,
                    f"common-n{n}-order{order_index}",
                )


def cycle111_child_cases(counts: Counter[str]) -> None:
    """Apply the adapter to the exact normalized child used in cycles 111--114."""
    for state in range(16):
        prefs = (
            BASE_ROWS[(state >> 0) & 1],
            BASE_ROWS[2 + ((state >> 1) & 1)],
            BASE_ROWS[4 + ((state >> 2) & 1)],
            BASE_ROWS[6 + ((state >> 3) & 1)],
            BASE_ROWS[8],
        )
        check_case(prefs, 4, counts, f"cycle111-state{state:04b}")


def adversarial_cases(
    sizes: Iterable[int], counts: Counter[str]
) -> None:
    for n in sizes:
        for family_name, family in (
            ("stair_pairs", stair_pairs),
            ("persistent_pair", persistent_pair_market),
        ):
            prefs = family(n)
            for output in (0, n // 2, n - 1):
                check_case(
                    prefs,
                    output,
                    counts,
                    f"{family_name}-n{n}",
                )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-exhaustive-n", type=int, default=4)
    parser.add_argument("--random-per-n", type=int, default=20_000)
    parser.add_argument("--max-random-n", type=int, default=9)
    parser.add_argument("--seed", type=int, default=115)
    args = parser.parse_args()

    counts: Counter[str] = Counter()
    exhaustive(args.max_exhaustive_n, counts)
    random_cases(
        args.random_per_n, args.max_random_n, args.seed, counts
    )
    cycle111_child_cases(counts)
    common_order_cases((8, 16, 32, 64, 128, 256, 512), counts)
    adversarial_cases((8, 16, 32, 64, 128, 256, 512), counts)
    print(
        "RELAY_ADAPTER"
        f" contracts={counts['contracts']}"
        f" true_cases={counts['true_cases']}"
        f" false_cases={counts['false_cases']}"
        f" contract_failures={counts['contract_failures']}"
        f" predicate_failures={counts['predicate_failures']}"
        f" oracle_failures={counts['oracle_failures']}"
    )


if __name__ == "__main__":
    main()
