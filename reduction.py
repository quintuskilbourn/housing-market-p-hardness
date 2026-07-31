"""Cycle 119: shared TTC circuits with OR and NOT gates.

Cycle 118 compiles shared OR DAGs by giving every circuit edge an exclusive
cycle-115 relay ``(r, g)``.  If the producer has normalized value

    x = [TTC(output) = output],

then the relay load has the complementary normalized value

    [TTC(g) = g] = not x.

Consequently a NOT gate needs no new combiner agent: it consumes one relay
edge and designates that edge's load as its output.  OR gates continue to use
cycle 118's fixed two-relay combiner.  Fanout is allocated immediately when a
node is created, so every later gate consumes a distinct rail.

This file implements that mixed compiler, an AND/OR/NOT-to-OR/NOT translation,
and allocation-level tests.  The tests compare the complete TTC allocation
with the composition lemmas' prediction, not only the final circuit bit, and
use the unchanged weak-core oracle on exhaustive and sampled cases.
"""
from __future__ import annotations

import argparse
import itertools
import random
from collections import Counter, deque
from collections.abc import Sequence
from typing import TypeAlias

from gadgets import expected_allocation
from fanout import (
    Prefs,
    Rail,
    _disjoint_union,
    _source,
    add_relay,
    connect_or_rails,
    expected_or_allocation,
)
from ttc import in_weak_core, rank_matrix, ttc


MixedGate: TypeAlias = tuple[str, int] | tuple[str, int, int]
GeneralGate: TypeAlias = tuple[str, int] | tuple[str, int, int]


def gate_inputs(gate: MixedGate | GeneralGate) -> tuple[int, ...]:
    kind = gate[0]
    if kind == "not" and len(gate) == 2:
        return (gate[1],)
    if kind in ("or", "and") and len(gate) == 3:
        return (gate[1], gate[2])
    raise ValueError(f"bad gate {gate}")


def compile_or_not_dag(
    source_bits: Sequence[bool],
    gates: Sequence[MixedGate],
) -> tuple[Prefs, tuple[int, ...], tuple[bool, ...], tuple[int, ...]]:
    """Compile a topologically ordered shared OR/NOT circuit.

    Nodes ``0..len(source_bits)-1`` are input nodes.  Each later gate may
    reference any earlier node.  One relay is preallocated per outgoing edge.
    A NOT gate consumes one rail and uses its load as its normalized output;
    an OR gate consumes two rails and appends the cycle-117 combiner agent.
    """
    source_count = len(source_bits)
    if source_count == 0:
        raise ValueError("at least one source is required")

    node_count = source_count + len(gates)
    outdegree = [0] * node_count
    for gate_index, gate in enumerate(gates):
        node = source_count + gate_index
        if gate[0] not in ("not", "or"):
            raise ValueError("mixed compiler accepts only not/or gates")
        for predecessor in gate_inputs(gate):
            if not 0 <= predecessor < node:
                raise ValueError("gate inputs must precede the gate")
            outdegree[predecessor] += 1

    prefs, source_outputs = _disjoint_union(
        [_source(bit) for bit in source_bits]
    )
    sigma = ttc(prefs)
    outputs = list(source_outputs)
    values = list(source_bits)
    available: list[deque[Rail]] = [deque() for _ in range(node_count)]

    def allocate_fanout(node: int) -> None:
        nonlocal prefs, sigma
        for _ in range(outdegree[node]):
            prefs, rail = add_relay(prefs, outputs[node])
            sigma = expected_allocation(sigma, outputs[node])
            available[node].append(rail)

    for node in range(source_count):
        allocate_fanout(node)

    gate_outputs: list[int] = []
    for gate_index, gate in enumerate(gates):
        node = source_count + gate_index
        kind = gate[0]
        if kind == "not":
            predecessor = gate[1]
            _relay, output = available[predecessor].popleft()
            value = not values[predecessor]
            # No market edit: the cycle-115 rail contract already says that
            # its load keeps its house exactly when the producer does not.
        else:
            left, right = gate[1], gate[2]
            left_rail = available[left].popleft()
            right_rail = available[right].popleft()
            prefs, output = connect_or_rails(
                prefs, left_rail, right_rail
            )
            sigma = expected_or_allocation(
                sigma,
                left_rail,
                right_rail,
                values[left],
                values[right],
            )
            value = values[left] or values[right]

        outputs.append(output)
        values.append(value)
        gate_outputs.append(output)
        allocate_fanout(node)

    if any(rails for rails in available):
        raise AssertionError("outdegree accounting left unused rails")
    edge_count = sum(len(gate_inputs(gate)) for gate in gates)
    expected_size = (
        2 * source_count
        + 2 * edge_count
        + sum(gate[0] == "or" for gate in gates)
    )
    if len(prefs) != expected_size:
        raise AssertionError(
            f"size contract failed actual={len(prefs)} "
            f"expected={expected_size}"
        )
    return prefs, tuple(gate_outputs), tuple(values), sigma


def translate_general_circuit(
    source_count: int,
    gates: Sequence[GeneralGate],
) -> tuple[tuple[MixedGate, ...], tuple[int, ...]]:
    """Replace every AND by ``not(or(not(a), not(b)))``.

    Returns the OR/NOT gates and, for every original gate, the corresponding
    node index in the translated circuit.
    """
    if source_count <= 0:
        raise ValueError("at least one source is required")
    translated: list[MixedGate] = []
    original_to_translated = list(range(source_count))
    original_gate_outputs: list[int] = []

    def append(gate: MixedGate) -> int:
        node = source_count + len(translated)
        translated.append(gate)
        return node

    for gate_index, gate in enumerate(gates):
        original_node = source_count + gate_index
        inputs = gate_inputs(gate)
        if any(not 0 <= predecessor < original_node for predecessor in inputs):
            raise ValueError("gate inputs must precede the gate")
        mapped = tuple(original_to_translated[item] for item in inputs)
        if gate[0] == "not":
            output = append(("not", mapped[0]))
        elif gate[0] == "or":
            output = append(("or", mapped[0], mapped[1]))
        elif gate[0] == "and":
            not_left = append(("not", mapped[0]))
            not_right = append(("not", mapped[1]))
            disjunction = append(("or", not_left, not_right))
            output = append(("not", disjunction))
        else:
            raise ValueError(f"bad gate {gate}")
        original_to_translated.append(output)
        original_gate_outputs.append(output)
    return tuple(translated), tuple(original_gate_outputs)


def evaluate_general(
    source_bits: Sequence[bool], gates: Sequence[GeneralGate]
) -> tuple[bool, ...]:
    values = list(source_bits)
    for gate in gates:
        inputs = gate_inputs(gate)
        if gate[0] == "not":
            values.append(not values[inputs[0]])
        elif gate[0] == "or":
            values.append(values[inputs[0]] or values[inputs[1]])
        elif gate[0] == "and":
            values.append(values[inputs[0]] and values[inputs[1]])
        else:
            raise ValueError(f"bad gate {gate}")
    return tuple(values)


def check_mixed(
    bits: Sequence[bool],
    gates: Sequence[MixedGate],
    counts: Counter[str],
    label: str,
    check_oracle: bool = True,
) -> None:
    prefs, outputs, values, expected = compile_or_not_dag(bits, gates)
    actual = ttc(prefs)
    counts["mixed_markets"] += 1
    counts["mixed_gates"] += len(gates)
    counts["mixed_not_gates"] += sum(gate[0] == "not" for gate in gates)
    counts["mixed_or_gates"] += sum(gate[0] == "or" for gate in gates)
    counts["largest_market"] = max(counts["largest_market"], len(prefs))
    if actual != expected:
        counts["allocation_failures"] += 1
        raise AssertionError(
            f"allocation failed label={label} bits={bits} gates={gates} "
            f"actual={actual} expected={expected}"
        )
    source_count = len(bits)
    for gate_index, output in enumerate(outputs):
        if (actual[output] == output) != values[source_count + gate_index]:
            counts["truth_failures"] += 1
            raise AssertionError(
                f"truth failed label={label} gate={gate_index}"
            )
    if check_oracle and not in_weak_core(rank_matrix(prefs), actual):
        counts["oracle_failures"] += 1
        raise AssertionError(f"oracle failed label={label}")
    counts["oracle_checks"] += check_oracle


def check_general(
    bits: Sequence[bool],
    gates: Sequence[GeneralGate],
    counts: Counter[str],
    label: str,
    check_oracle: bool = True,
) -> None:
    translated, original_outputs = translate_general_circuit(
        len(bits), gates
    )
    prefs, translated_outputs, translated_values, expected = (
        compile_or_not_dag(bits, translated)
    )
    actual = ttc(prefs)
    original_values = evaluate_general(bits, gates)
    counts["general_markets"] += 1
    counts["general_gates"] += len(gates)
    counts["translated_gates"] += len(translated)
    counts["largest_market"] = max(counts["largest_market"], len(prefs))
    if actual != expected:
        counts["allocation_failures"] += 1
        raise AssertionError(
            f"translated allocation failed label={label} bits={bits} "
            f"gates={gates} actual={actual} expected={expected}"
        )
    translated_source_count = len(bits)
    for original_gate_index, translated_node in enumerate(original_outputs):
        translated_gate_index = translated_node - translated_source_count
        output_agent = translated_outputs[translated_gate_index]
        wanted = original_values[len(bits) + original_gate_index]
        observed = actual[output_agent] == output_agent
        if observed != wanted:
            counts["translation_failures"] += 1
            raise AssertionError(
                f"translation failed label={label} "
                f"original_gate={original_gate_index}"
            )
        if translated_values[translated_node] != wanted:
            raise AssertionError("internal translated value mismatch")
    if check_oracle and not in_weak_core(rank_matrix(prefs), actual):
        counts["oracle_failures"] += 1
        raise AssertionError(f"translated oracle failed label={label}")
    counts["oracle_checks"] += check_oracle


def mixed_gate_choices(node_count: int) -> tuple[MixedGate, ...]:
    return tuple(
        [("not", node) for node in range(node_count)]
        + [
            ("or", left, right)
            for left in range(node_count)
            for right in range(node_count)
        ]
    )


def exhaustive_mixed(
    max_sources: int, max_gates: int, counts: Counter[str]
) -> None:
    before = counts["mixed_markets"]
    for source_count in range(1, max_sources + 1):
        topologies: list[tuple[MixedGate, ...]] = [()]
        frontier: list[tuple[MixedGate, ...]] = [()]
        for gate_index in range(max_gates):
            frontier = [
                prefix + (gate,)
                for prefix in frontier
                for gate in mixed_gate_choices(source_count + gate_index)
            ]
            topologies.extend(frontier)
        for bits in itertools.product((False, True), repeat=source_count):
            for topology in topologies:
                check_mixed(
                    bits,
                    topology,
                    counts,
                    f"exhaustive-s{source_count}-bits{bits}",
                )
    print(
        "EXHAUSTIVE_MIXED"
        f" max_sources={max_sources}"
        f" max_gates={max_gates}"
        f" markets={counts['mixed_markets'] - before}",
        flush=True,
    )


def exhaustive_general(
    max_sources: int, max_gates: int, counts: Counter[str]
) -> None:
    before = counts["general_markets"]
    for source_count in range(1, max_sources + 1):
        topologies: list[tuple[GeneralGate, ...]] = [()]
        frontier: list[tuple[GeneralGate, ...]] = [()]
        for gate_index in range(max_gates):
            node_count = source_count + gate_index
            choices: list[GeneralGate] = [
                ("not", node) for node in range(node_count)
            ]
            choices.extend(
                (kind, left, right)
                for kind in ("or", "and")
                for left in range(node_count)
                for right in range(node_count)
            )
            frontier = [
                prefix + (gate,)
                for prefix in frontier
                for gate in choices
            ]
            topologies.extend(frontier)
        for bits in itertools.product((False, True), repeat=source_count):
            for topology in topologies:
                check_general(
                    bits,
                    topology,
                    counts,
                    f"exhaustive-general-s{source_count}-bits{bits}",
                )
    print(
        "EXHAUSTIVE_GENERAL"
        f" max_sources={max_sources}"
        f" max_gates={max_gates}"
        f" markets={counts['general_markets'] - before}",
        flush=True,
    )


def random_mixed(
    samples: int,
    max_sources: int,
    max_gates: int,
    seed: int,
    counts: Counter[str],
) -> None:
    rng = random.Random(seed)
    before = counts["mixed_markets"]
    for sample in range(samples):
        source_count = rng.randint(1, max_sources)
        gate_count = rng.randint(1, max_gates)
        bits = [bool(rng.getrandbits(1)) for _ in range(source_count)]
        gates: list[MixedGate] = []
        for gate_index in range(gate_count):
            node_count = source_count + gate_index
            if rng.getrandbits(1):
                gates.append(("not", rng.randrange(node_count)))
            else:
                gates.append(
                    (
                        "or",
                        rng.randrange(node_count),
                        rng.randrange(node_count),
                    )
                )
        check_mixed(
            bits,
            gates,
            counts,
            f"random-mixed-{sample}",
            check_oracle=sample % 10 == 0,
        )
    print(
        "RANDOM_MIXED"
        f" markets={counts['mixed_markets'] - before}"
        f" max_sources={max_sources}"
        f" max_gates={max_gates}",
        flush=True,
    )


def random_general(
    samples: int,
    max_sources: int,
    max_gates: int,
    seed: int,
    counts: Counter[str],
) -> None:
    rng = random.Random(seed)
    before = counts["general_markets"]
    for sample in range(samples):
        source_count = rng.randint(1, max_sources)
        gate_count = rng.randint(1, max_gates)
        bits = [bool(rng.getrandbits(1)) for _ in range(source_count)]
        gates: list[GeneralGate] = []
        for gate_index in range(gate_count):
            node_count = source_count + gate_index
            kind = rng.choice(("not", "or", "and"))
            if kind == "not":
                gates.append((kind, rng.randrange(node_count)))
            else:
                gates.append(
                    (
                        kind,
                        rng.randrange(node_count),
                        rng.randrange(node_count),
                    )
                )
        check_general(
            bits,
            gates,
            counts,
            f"random-general-{sample}",
            check_oracle=sample % 10 == 0,
        )
    print(
        "RANDOM_GENERAL"
        f" markets={counts['general_markets'] - before}"
        f" max_sources={max_sources}"
        f" max_gates={max_gates}",
        flush=True,
    )


def adversarial_dags(max_depth: int, counts: Counter[str]) -> None:
    before = counts["mixed_markets"]
    depths: list[int] = []
    depth = 1
    while depth <= max_depth:
        depths.append(depth)
        depth *= 2
    if max_depth > 0 and (not depths or depths[-1] != max_depth):
        depths.append(max_depth)
    for bit in (False, True):
        for depth in depths:
            not_chain: list[MixedGate] = []
            output = 0
            for _ in range(depth):
                not_chain.append(("not", output))
                output += 1
            check_mixed(
                (bit,),
                not_chain,
                counts,
                f"adversarial-not-chain-bit{int(bit)}-d{depth}",
            )

            reconvergent: list[MixedGate] = []
            output = 0
            for _ in range(depth):
                negated = 1 + len(reconvergent)
                reconvergent.append(("not", output))
                disjunction = 1 + len(reconvergent)
                reconvergent.append(("or", output, negated))
                output = disjunction
            check_mixed(
                (bit,),
                reconvergent,
                counts,
                f"adversarial-reconvergent-bit{int(bit)}-d{depth}",
            )
    print(
        "ADVERSARIAL_DAGS"
        f" markets={counts['mixed_markets'] - before}"
        f" max_depth={max_depth}",
        flush=True,
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-exhaustive-sources", type=int, default=3)
    parser.add_argument("--max-exhaustive-gates", type=int, default=3)
    parser.add_argument("--max-general-sources", type=int, default=2)
    parser.add_argument("--max-general-gates", type=int, default=2)
    parser.add_argument("--random-mixed", type=int, default=25_000)
    parser.add_argument("--random-general", type=int, default=25_000)
    parser.add_argument("--max-random-sources", type=int, default=9)
    parser.add_argument("--max-random-gates", type=int, default=24)
    parser.add_argument("--max-adversarial-depth", type=int, default=256)
    parser.add_argument("--seed", type=int, default=119)
    args = parser.parse_args()

    counts: Counter[str] = Counter()
    exhaustive_mixed(
        args.max_exhaustive_sources,
        args.max_exhaustive_gates,
        counts,
    )
    exhaustive_general(
        args.max_general_sources,
        args.max_general_gates,
        counts,
    )
    random_mixed(
        args.random_mixed,
        args.max_random_sources,
        args.max_random_gates,
        args.seed,
        counts,
    )
    random_general(
        args.random_general,
        args.max_random_sources,
        args.max_random_gates,
        args.seed + 1,
        counts,
    )
    adversarial_dags(args.max_adversarial_depth, counts)
    print(
        "OR_NOT_CIRCUIT"
        f" mixed_markets={counts['mixed_markets']}"
        f" mixed_gates={counts['mixed_gates']}"
        f" mixed_not_gates={counts['mixed_not_gates']}"
        f" mixed_or_gates={counts['mixed_or_gates']}"
        f" general_markets={counts['general_markets']}"
        f" general_gates={counts['general_gates']}"
        f" translated_gates={counts['translated_gates']}"
        f" largest_market={counts['largest_market']}"
        f" oracle_checks={counts['oracle_checks']}"
        f" allocation_failures={counts['allocation_failures']}"
        f" truth_failures={counts['truth_failures']}"
        f" translation_failures={counts['translation_failures']}"
        f" oracle_failures={counts['oracle_failures']}"
    )


if __name__ == "__main__":
    main()
