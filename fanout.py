"""Cycle 118: serial relay fanout and shared OR-DAG composition.

Cycle 115's relay adapter may be applied repeatedly to the *same* normalized
output ``o``.  If ``x = [TTC(o) = o]`` is true, every new relay/load pair
swaps.  If ``x`` is false, the new relays serially subdivide the unique TTC
cycle edge entering ``o``; every relay leaves on that cycle and every load
keeps its own house.  Thus each pair is an exclusive copy of the same bit.

This file also factors cycle 117's OR combiner away from its disjoint-child
wrapper: ``connect_or_rails`` consumes two already-created relay pairs in one
shared market.  ``compile_or_dag`` uses those operations topologically, with
one serial relay per outgoing wire.  A computed gate output can consequently
feed several later gates without duplicating its upstream submarket.

The tests compare the complete TTC allocation after every construction with
the allocation predicted by the cycle-115 and cycle-117 contracts, check all
gate truth values, and referee final allocations with unchanged weakcore.py.
"""
from __future__ import annotations

import argparse
import itertools
import random
from collections import Counter, deque
from collections.abc import Iterable, Sequence

from gadgets import persistent_pair_market, stair_pairs
from gadgets import expected_allocation, relay_adapter
from ttc import (
    all_markets,
    in_weak_core,
    rank_matrix,
    random_market,
    ttc,
)


Prefs = tuple[tuple[int, ...], ...]
Rail = tuple[int, int]


def _insert_after(
    row: Sequence[int], predecessor: int, house: int
) -> tuple[int, ...]:
    without = [item for item in row if item != house]
    position = without.index(predecessor) + 1
    without.insert(position, house)
    return tuple(without)


def add_relay(
    prefs: Sequence[Sequence[int]], output: int
) -> tuple[Prefs, Rail]:
    """Attach one cycle-115 relay and return its fresh ``(relay, load)``."""
    old_n = len(prefs)
    return relay_adapter(prefs, output), (old_n, old_n + 1)


def add_fanout(
    prefs: Sequence[Sequence[int]], output: int, copies: int
) -> tuple[Prefs, tuple[Rail, ...]]:
    """Create ``copies`` serial relay pairs for the same normalized output."""
    result: Prefs = tuple(tuple(row) for row in prefs)
    rails: list[Rail] = []
    for _ in range(copies):
        result, rail = add_relay(result, output)
        rails.append(rail)
    return result, tuple(rails)


def connect_or_rails(
    prefs: Sequence[Sequence[int]], left: Rail, right: Rail
) -> tuple[Prefs, int]:
    """Consume two exclusive rails and append a normalized OR output.

    This is exactly cycle 117's three-row combiner, but both rails already
    live in the same market.  The caller must not reuse either rail.
    """
    left_relay, left_load = left
    right_relay, right_load = right
    gate = len(prefs)
    rows = [tuple(row) + (gate,) for row in prefs]
    rows[left_load] = _insert_after(
        rows[left_load], left_relay, right_load
    )
    rows[right_load] = _insert_after(
        rows[right_load], right_relay, gate
    )
    rows.append(
        (left_load, gate)
        + tuple(
            house
            for house in range(gate)
            if house != left_load
        )
    )
    return tuple(rows), gate


def expected_or_allocation(
    sigma: Sequence[int],
    left: Rail,
    right: Rail,
    left_value: bool,
    right_value: bool,
) -> tuple[int, ...]:
    """Allocation-level cycle-117 contract in a shared market."""
    result = list(sigma)
    gate = len(result)
    if left_value or right_value:
        result.append(gate)
    else:
        _, left_load = left
        _, right_load = right
        result[left_load] = right_load
        result[right_load] = gate
        result.append(left_load)
    return tuple(result)


def _disjoint_union(
    modules: Sequence[tuple[Sequence[Sequence[int]], int]]
) -> tuple[Prefs, tuple[int, ...]]:
    total = sum(len(prefs) for prefs, _ in modules)
    rows: list[tuple[int, ...]] = []
    outputs: list[int] = []
    offset = 0
    for prefs, output in modules:
        local = set(range(offset, offset + len(prefs)))
        outsiders = tuple(house for house in range(total) if house not in local)
        rows.extend(
            tuple(offset + house for house in row) + outsiders
            for row in prefs
        )
        outputs.append(offset + output)
        offset += len(prefs)
    return tuple(rows), tuple(outputs)


def _source(value: bool) -> tuple[Prefs, int]:
    if value:
        return (((0, 1), (1, 0)), 0)
    return (((1, 0), (0, 1)), 0)


def compile_or_dag(
    source_bits: Sequence[bool],
    gate_inputs: Sequence[tuple[int, int]],
) -> tuple[Prefs, tuple[int, ...], tuple[bool, ...], tuple[int, ...]]:
    """Compile an arbitrary topologically ordered fanout OR circuit.

    Nodes ``0..len(source_bits)-1`` are sources.  Gate ``g`` has node index
    ``len(source_bits)+g`` and may refer to any smaller node, including using
    one predecessor twice.  Source bits affect only their two original rows;
    all relay and combiner rows are fixed by circuit topology.
    """
    source_count = len(source_bits)
    for gate_index, (left, right) in enumerate(gate_inputs):
        node = source_count + gate_index
        if not (0 <= left < node and 0 <= right < node):
            raise ValueError("gate inputs must precede the gate")

    outdegree = [0] * (source_count + len(gate_inputs))
    for left, right in gate_inputs:
        outdegree[left] += 1
        outdegree[right] += 1

    prefs, source_outputs = _disjoint_union(
        [_source(bit) for bit in source_bits]
    )
    sigma = ttc(prefs)
    node_outputs = list(source_outputs)
    node_values = list(source_bits)
    available: list[deque[Rail]] = [
        deque() for _ in range(source_count + len(gate_inputs))
    ]

    for node in range(source_count):
        for _ in range(outdegree[node]):
            old_n = len(prefs)
            prefs, rail = add_relay(prefs, node_outputs[node])
            sigma = expected_allocation(sigma, node_outputs[node])
            assert rail == (old_n, old_n + 1)
            available[node].append(rail)

    gate_outputs: list[int] = []
    for gate_index, (left, right) in enumerate(gate_inputs):
        node = source_count + gate_index
        left_rail = available[left].popleft()
        right_rail = available[right].popleft()
        prefs, output = connect_or_rails(prefs, left_rail, right_rail)
        sigma = expected_or_allocation(
            sigma,
            left_rail,
            right_rail,
            node_values[left],
            node_values[right],
        )
        value = node_values[left] or node_values[right]
        node_outputs.append(output)
        node_values.append(value)
        gate_outputs.append(output)
        for _ in range(outdegree[node]):
            prefs, rail = add_relay(prefs, output)
            sigma = expected_allocation(sigma, output)
            available[node].append(rail)

    if any(available_node for available_node in available):
        raise AssertionError("outdegree accounting left unused rails")
    return prefs, tuple(gate_outputs), tuple(node_values), sigma


def check_fanout_case(
    prefs: Sequence[Sequence[int]],
    output: int,
    copies: int,
    counts: Counter[str],
    label: str,
    check_oracle: bool = True,
) -> None:
    old_sigma = ttc(prefs)
    expected = old_sigma
    adapted: Prefs = tuple(tuple(row) for row in prefs)
    rails: list[Rail] = []
    for _ in range(copies):
        adapted, rail = add_relay(adapted, output)
        expected = expected_allocation(expected, output)
        rails.append(rail)
        counts["relay_contracts"] += 1
    actual = ttc(adapted)
    value = old_sigma[output] == output
    counts["fanout_markets"] += 1
    counts[f"fanout_value_{int(value)}"] += 1
    if actual != expected:
        counts["fanout_allocation_failures"] += 1
        raise AssertionError(
            f"fanout allocation failed label={label} output={output} "
            f"copies={copies} old_sigma={old_sigma} actual={actual} "
            f"expected={expected}"
        )
    for relay, load in rails:
        rail_value = actual[load] == relay
        if rail_value != value:
            counts["fanout_signal_failures"] += 1
            raise AssertionError(
                f"fanout signal failed label={label} rail={(relay, load)}"
            )
    if check_oracle and not in_weak_core(rank_matrix(adapted), actual):
        counts["oracle_failures"] += 1
        raise AssertionError(f"fanout oracle failed label={label}")


def check_dag(
    bits: Sequence[bool],
    gates: Sequence[tuple[int, int]],
    counts: Counter[str],
    label: str,
    check_oracle: bool = True,
) -> None:
    prefs, gate_outputs, values, expected = compile_or_dag(bits, gates)
    actual = ttc(prefs)
    counts["dag_markets"] += 1
    counts["dag_gates"] += len(gates)
    if actual != expected:
        counts["dag_allocation_failures"] += 1
        raise AssertionError(
            f"DAG allocation failed label={label} bits={bits} "
            f"gates={gates} actual={actual} expected={expected}"
        )
    source_count = len(bits)
    for gate_index, output in enumerate(gate_outputs):
        if (actual[output] == output) != values[source_count + gate_index]:
            counts["dag_truth_failures"] += 1
            raise AssertionError(
                f"DAG truth failed label={label} gate={gate_index}"
            )
    if check_oracle and not in_weak_core(rank_matrix(prefs), actual):
        counts["oracle_failures"] += 1
        raise AssertionError(f"DAG oracle failed label={label}")


def exhaustive_fanout(max_n: int, max_copies: int, counts: Counter[str]) -> None:
    before = counts["fanout_markets"]
    for n in range(1, max_n + 1):
        for market_index, prefs in enumerate(all_markets(n)):
            for output in range(n):
                for copies in range(1, max_copies + 1):
                    check_fanout_case(
                        prefs,
                        output,
                        copies,
                        counts,
                        f"exhaustive-n{n}-m{market_index}",
                    )
    print(
        "EXHAUSTIVE_FANOUT"
        f" max_n={max_n}"
        f" max_copies={max_copies}"
        f" markets={counts['fanout_markets'] - before}",
        flush=True,
    )


def exhaustive_dags(
    max_sources: int, max_gates: int, counts: Counter[str]
) -> None:
    before = counts["dag_markets"]
    for source_count in range(1, max_sources + 1):
        bit_vectors = itertools.product((False, True), repeat=source_count)
        topologies: list[tuple[tuple[int, int], ...]] = [()]
        for gate_index in range(max_gates):
            node_count = source_count + gate_index
            topologies = [
                prefix + (inputs,)
                for prefix in topologies
                for inputs in itertools.product(range(node_count), repeat=2)
            ]
        for bits in bit_vectors:
            for gates in topologies:
                check_dag(
                    bits,
                    gates,
                    counts,
                    f"exhaustive-s{source_count}-bits{bits}",
                )
    print(
        "EXHAUSTIVE_DAGS"
        f" max_sources={max_sources}"
        f" gates={max_gates}"
        f" markets={counts['dag_markets'] - before}",
        flush=True,
    )


def random_fanout(
    samples: int, max_n: int, max_copies: int, seed: int,
    counts: Counter[str],
) -> None:
    rng = random.Random(seed)
    before = counts["fanout_markets"]
    for sample in range(samples):
        n = rng.randint(1, max_n)
        prefs = random_market(n, rng)
        check_fanout_case(
            prefs,
            rng.randrange(n),
            rng.randint(1, max_copies),
            counts,
            f"random-{sample}-n{n}",
        )
    print(
        "RANDOM_FANOUT"
        f" markets={counts['fanout_markets'] - before}"
        f" max_n={max_n}"
        f" max_copies={max_copies}",
        flush=True,
    )


def random_dags(
    samples: int, max_sources: int, max_gates: int, seed: int,
    counts: Counter[str],
) -> None:
    rng = random.Random(seed)
    before = counts["dag_markets"]
    largest_agents = 0
    for sample in range(samples):
        source_count = rng.randint(1, max_sources)
        gate_count = rng.randint(1, max_gates)
        bits = [bool(rng.getrandbits(1)) for _ in range(source_count)]
        gates = []
        for gate_index in range(gate_count):
            node_count = source_count + gate_index
            gates.append(
                (rng.randrange(node_count), rng.randrange(node_count))
            )
        largest_agents = max(
            largest_agents, 2 * source_count + 5 * gate_count
        )
        check_dag(
            bits,
            gates,
            counts,
            f"random-dag-{sample}",
            check_oracle=sample % 10 == 0,
        )
    print(
        "RANDOM_DAGS"
        f" markets={counts['dag_markets'] - before}"
        f" max_sources={max_sources}"
        f" max_gates={max_gates}"
        f" largest_agents={largest_agents}",
        flush=True,
    )


def adversarial_fanout(
    sizes: Iterable[int], copies: int, counts: Counter[str]
) -> None:
    before = counts["fanout_markets"]
    for n in sizes:
        families = (
            ("stair", stair_pairs(n)),
            ("persistent", persistent_pair_market(n)),
            ("common", (tuple(range(n)),) * n),
        )
        for family_name, prefs in families:
            for output in (0, n // 2, n - 1):
                check_fanout_case(
                    prefs,
                    output,
                    copies,
                    counts,
                    f"adversarial-{family_name}-n{n}",
                )
    print(
        "ADVERSARIAL_FANOUT"
        f" markets={counts['fanout_markets'] - before}"
        f" copies={copies}",
        flush=True,
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-exhaustive-n", type=int, default=3)
    parser.add_argument("--max-exhaustive-copies", type=int, default=4)
    parser.add_argument("--max-exhaustive-sources", type=int, default=3)
    parser.add_argument("--max-exhaustive-gates", type=int, default=3)
    parser.add_argument("--random-fanout", type=int, default=100_000)
    parser.add_argument("--random-dags", type=int, default=10_000)
    parser.add_argument("--max-random-n", type=int, default=9)
    parser.add_argument("--max-random-copies", type=int, default=16)
    parser.add_argument("--max-random-sources", type=int, default=8)
    parser.add_argument("--max-random-gates", type=int, default=16)
    parser.add_argument("--seed", type=int, default=118)
    args = parser.parse_args()

    counts: Counter[str] = Counter()
    exhaustive_fanout(
        args.max_exhaustive_n,
        args.max_exhaustive_copies,
        counts,
    )
    exhaustive_dags(
        args.max_exhaustive_sources,
        args.max_exhaustive_gates,
        counts,
    )
    random_fanout(
        args.random_fanout,
        args.max_random_n,
        args.max_random_copies,
        args.seed,
        counts,
    )
    random_dags(
        args.random_dags,
        args.max_random_sources,
        args.max_random_gates,
        args.seed + 1,
        counts,
    )
    adversarial_fanout(
        (8, 16, 32, 64, 128, 256, 512),
        32,
        counts,
    )
    print(
        "RELAY_FANOUT"
        f" fanout_markets={counts['fanout_markets']}"
        f" relay_contracts={counts['relay_contracts']}"
        f" values={counts['fanout_value_0']},{counts['fanout_value_1']}"
        f" dag_markets={counts['dag_markets']}"
        f" dag_gates={counts['dag_gates']}"
        f" fanout_allocation_failures="
        f"{counts['fanout_allocation_failures']}"
        f" fanout_signal_failures={counts['fanout_signal_failures']}"
        f" dag_allocation_failures={counts['dag_allocation_failures']}"
        f" dag_truth_failures={counts['dag_truth_failures']}"
        f" oracle_failures={counts['oracle_failures']}"
    )


if __name__ == "__main__":
    main()
