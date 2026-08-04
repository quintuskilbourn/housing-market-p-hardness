"""Brute-force Lemma C directly from the definitions.

This checker deliberately does not import the reduction's TTC or graph code.  It
compares four independently stated predicates on arbitrary allocations:

* weak blocking by a coalition and a permutation of its endowments;
* a strict-edge directed simple cycle (including length-one cycles);
* a closed walk containing a strict edge, via reachability; and
* inequality with the TTC allocation.
"""

from __future__ import annotations

import itertools
import random


def ranks(preferences):
    return [{house: position for position, house in enumerate(row)}
            for row in preferences]


def is_blocked(preferences, allocation):
    """Section 1.1 verbatim: weak for all coalition members, strict for one."""
    rank = ranks(preferences)
    agents = range(len(preferences))
    for size in range(1, len(preferences) + 1):
        for coalition in itertools.combinations(agents, size):
            for reassignment in itertools.permutations(coalition):
                comparisons = [
                    rank[agent][house] - rank[agent][allocation[agent]]
                    for agent, house in zip(coalition, reassignment)
                ]
                if all(value <= 0 for value in comparisons) and any(
                    value < 0 for value in comparisons
                ):
                    return True
    return False


def edge(preferences, allocation, source, target):
    rank = ranks(preferences)
    comparison = rank[source][target] - rank[source][allocation[source]]
    return comparison <= 0, comparison < 0


def has_strict_simple_cycle(preferences, allocation):
    """Enumerate vertex-simple directed cycles, including self-loops."""
    agents = tuple(range(len(preferences)))
    for size in range(1, len(agents) + 1):
        for vertices in itertools.combinations(agents, size):
            # Fix the least vertex first to remove rotational duplicates.
            start = vertices[0]
            for suffix in itertools.permutations(vertices[1:]):
                cycle = (start,) + suffix
                arcs = list(zip(cycle, cycle[1:] + cycle[:1]))
                labels = [edge(preferences, allocation, u, v) for u, v in arcs]
                if all(present for present, _ in labels) and any(
                    strict for _, strict in labels
                ):
                    return True
    return False


def has_strict_closed_walk(preferences, allocation):
    """A strict arc u->v lies on a closed walk exactly when v reaches u."""
    n = len(preferences)
    adjacency = [
        [target for target in range(n)
         if edge(preferences, allocation, source, target)[0]]
        for source in range(n)
    ]
    for source in range(n):
        for target in adjacency[source]:
            if not edge(preferences, allocation, source, target)[1]:
                continue
            seen = {target}
            stack = [target]
            while stack:
                current = stack.pop()
                for successor in adjacency[current]:
                    if successor not in seen:
                        seen.add(successor)
                        stack.append(successor)
            if source in seen:
                return True
    return False


def ttc(preferences):
    remaining = set(range(len(preferences)))
    allocation = [None] * len(preferences)
    while remaining:
        pointing = {
            agent: next(house for house in preferences[agent] if house in remaining)
            for agent in remaining
        }
        cyclic = set()
        for start in remaining:
            path = []
            position = {}
            current = start
            while current not in position and current not in cyclic:
                position[current] = len(path)
                path.append(current)
                current = pointing[current]
            if current in position:
                cyclic.update(path[position[current]:])
        assert cyclic
        for agent in cyclic:
            allocation[agent] = pointing[agent]
        remaining.difference_update(cyclic)
    return tuple(allocation)


def check_case(preferences, allocation, counters):
    blocked = is_blocked(preferences, allocation)
    simple_cycle = has_strict_simple_cycle(preferences, allocation)
    closed_walk = has_strict_closed_walk(preferences, allocation)
    ttc_allocation = ttc(preferences)
    results = (blocked, simple_cycle, closed_walk, allocation != ttc_allocation)
    assert len(set(results)) == 1, (
        preferences, allocation, ttc_allocation, results
    )
    counters["pairs"] += 1
    counters["ttc"] += allocation == ttc_allocation
    counters["non_ttc"] += allocation != ttc_allocation
    counters["blocked"] += blocked
    counters["strict_self_loop"] += any(
        edge(preferences, allocation, agent, agent)[1]
        for agent in range(len(preferences))
    )


def main():
    counters = {
        "pairs": 0,
        "ttc": 0,
        "non_ttc": 0,
        "blocked": 0,
        "strict_self_loop": 0,
    }

    for n in (1, 2, 3):
        orders = list(itertools.permutations(range(n)))
        for preferences in itertools.product(orders, repeat=n):
            for allocation in orders:
                check_case(preferences, allocation, counters)
    print("exhaustive n=1..3", counters)

    rng = random.Random(0xC1C1E)
    random_pairs = 0
    for n, market_count in ((4, 100), (5, 20)):
        orders = list(itertools.permutations(range(n)))
        for _ in range(market_count):
            preferences = tuple(rng.choice(orders) for _ in range(n))
            # Include TTC and arbitrary non-TTC allocations for every market.
            allocations = {ttc(preferences)}
            while len(allocations) < 13:
                allocations.add(rng.choice(orders))
            for allocation in allocations:
                check_case(preferences, allocation, counters)
                random_pairs += 1
    print("random n=4..5 pairs", random_pairs)
    print("total", counters)
    print("PASS: blocking == strict simple cycle == strict closed walk == non-TTC")


if __name__ == "__main__":
    main()
