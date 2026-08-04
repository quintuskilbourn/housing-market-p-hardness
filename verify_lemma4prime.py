"""Exhaustive finite check of Lemma 4' on small compiled markets.

For every OR prefix of every one- and two-source circuit with at most three
topologically ordered gates, this checker verifies E, H, the displayed
allocation, and the complete cycle analysis in the weak-improvement digraph.

Cycle exhaustiveness is decided by strongly connected components: an edge is
on a directed cycle iff its endpoints are in the same SCC.  Thus checking all
strict edges and every outgoing edge of each edited row covers all cycles,
without sampling or imposing a cycle-length bound.
"""
from __future__ import annotations

import itertools
from collections import Counter, deque
from collections.abc import Sequence

from fanout import _disjoint_union, _source, add_relay, connect_or_rails
from reduction import gate_inputs
from ttc import ttc


Prefs = tuple[tuple[int, ...], ...]
Rail = tuple[int, int]


def weak_edges(prefs: Prefs, sigma: Sequence[int]):
    ranks = [{house: rank for rank, house in enumerate(row)} for row in prefs]
    edges = []
    for agent, assigned in enumerate(sigma):
        cutoff = ranks[agent][assigned]
        edges.append(tuple(
            (house, ranks[agent][house] < cutoff)
            for house in range(len(prefs))
            if ranks[agent][house] <= cutoff
        ))
    return tuple(edges)


def strongly_connected_components(edges):
    """Tarjan SCCs, returned as a vertex -> frozenset map."""
    index = 0
    indices = {}
    low = {}
    stack = []
    on_stack = set()
    components = []

    def visit(vertex):
        nonlocal index
        indices[vertex] = low[vertex] = index
        index += 1
        stack.append(vertex)
        on_stack.add(vertex)
        for target, _strict in edges[vertex]:
            if target not in indices:
                visit(target)
                low[vertex] = min(low[vertex], low[target])
            elif target in on_stack:
                low[vertex] = min(low[vertex], indices[target])
        if low[vertex] == indices[vertex]:
            component = set()
            while True:
                member = stack.pop()
                on_stack.remove(member)
                component.add(member)
                if member == vertex:
                    break
            components.append(frozenset(component))

    for vertex in range(len(edges)):
        if vertex not in indices:
            visit(vertex)
    return {vertex: component for component in components for vertex in component}


def holder(sigma: Sequence[int], house: int) -> int:
    return sigma.index(house)


def verify_e_h(prefs, sigma, available, values):
    ranks = [{house: rank for rank, house in enumerate(row)} for row in prefs]
    for node, queue in enumerate(available):
        for relay, load in queue:
            # E: nobody strictly prefers the queued load to their assignment.
            for agent, assigned in enumerate(sigma):
                assert ranks[agent][load] >= ranks[agent][assigned], (
                    "E", node, (relay, load), agent, assigned
                )
            expected_holder = relay if values[node] else load
            assert holder(sigma, load) == expected_holder, (
                "H", node, (relay, load), holder(sigma, load), expected_holder
            )
            # The Lemma 4' edge table also needs the load's assignment.  This
            # follows in compiled markets, but is not itself stated by E or H.
            expected_assignment = relay if values[node] else load
            assert sigma[load] == expected_assignment, (
                "load-assignment", node, (relay, load), sigma[load],
                expected_assignment
            )


def check_or(base, left, right, left_value, right_value, counts):
    sigma = ttc(base)
    r1, l1 = left
    r2, l2 = right
    plus, gate = connect_or_rails(base, left, right)
    case = (int(left_value), int(right_value))

    expected = list(sigma)
    if left_value or right_value:
        expected.append(gate)
    else:
        expected[l1] = l2
        expected[l2] = gate
        expected.append(l1)
    expected = tuple(expected)
    assert ttc(plus) == expected, ("allocation", case)

    edges = weak_edges(plus, expected)
    scc = strongly_connected_components(edges)

    strict_cycle_edges = [
        (source, target)
        for source, row in enumerate(edges)
        for target, strict in row
        if strict and scc[source] == scc[target]
    ]
    assert not strict_cycle_edges, ("strict-cycle", case, strict_cycle_edges)

    # An outgoing edge of an edited row is used by some directed cycle exactly
    # when its target is in the row owner's SCC.  These are therefore all such
    # edges, not merely cycles found up to a chosen length.
    cyclic_edited_edges = {
        source: {(target, strict) for target, strict in edges[source]
                 if scc[source] == scc[target]}
        for source in (l1, l2, gate)
    }
    expected_cyclic = {
        (1, 1): {l1: {(r1, False)}, l2: {(r2, False)}, gate: {(gate, False)}},
        (1, 0): {l1: {(r1, False)}, l2: {(l2, False)}, gate: {(gate, False)}},
        (0, 1): {l1: {(l1, False)}, l2: {(r2, False)}, gate: {(gate, False)}},
        (0, 0): {l1: {(l2, False)}, l2: {(gate, False)}, gate: {(l1, False)}},
    }[case]
    assert cyclic_edited_edges == expected_cyclic, (
        "edited-row-cycle-coverage", case, cyclic_edited_edges, expected_cyclic
    )

    # Exact SCCs give every possible cycle through g, l1, and l2.
    expected_scc = {
        (1, 1): {l1: {l1, r1}, l2: {l2, r2}, gate: {gate}},
        (1, 0): {l1: {l1, r1}, l2: {l2}, gate: {gate}},
        (0, 1): {l1: {l1}, l2: {l2, r2}, gate: {gate}},
        (0, 0): {l1: {l1, l2, gate}, l2: {l1, l2, gate},
                 gate: {l1, l2, gate}},
    }[case]
    for vertex in (l1, l2, gate):
        assert set(scc[vertex]) == expected_scc[vertex], (
            "vertex-cycle-coverage", case, vertex, scc[vertex],
            expected_scc[vertex]
        )

    counts["or_prefixes"] += 1
    counts[f"case_{case[0]}{case[1]}"] += 1
    counts["strict_edges_checked"] += sum(
        strict for row in edges for _target, strict in row
    )
    counts["edited_edges_checked"] += sum(
        len(edges[vertex]) for vertex in (l1, l2, gate)
    )


def replay(bits, gates, counts):
    node_count = len(bits) + len(gates)
    outdegree = [0] * node_count
    for gate in gates:
        for predecessor in gate_inputs(gate):
            outdegree[predecessor] += 1

    prefs, source_outputs = _disjoint_union([_source(bit) for bit in bits])
    outputs = list(source_outputs)
    values = list(bits)
    available = [deque() for _ in range(node_count)]

    def fanout(node):
        nonlocal prefs
        for _ in range(outdegree[node]):
            prefs, rail = add_relay(prefs, outputs[node])
            available[node].append(rail)

    for node in range(len(bits)):
        fanout(node)

    for gate in gates:
        node = len(outputs)
        verify_e_h(prefs, ttc(prefs), available, values)
        if gate[0] == "not":
            _relay, output = available[gate[1]].popleft()
            value = not values[gate[1]]
        else:
            left = available[gate[1]].popleft()
            right = available[gate[2]].popleft()
            check_or(prefs, left, right, values[gate[1]], values[gate[2]], counts)
            prefs, output = connect_or_rails(prefs, left, right)
            value = values[gate[1]] or values[gate[2]]
        outputs.append(output)
        values.append(value)
        fanout(node)

    counts["compiled_markets"] += 1


def gate_choices(node):
    return ([('not', predecessor) for predecessor in range(node)] +
            [('or', left, right) for left in range(node)
             for right in range(node)])


def main():
    counts = Counter()
    for source_count in (1, 2):
        for bits in itertools.product((False, True), repeat=source_count):
            frontier = [()]
            for gate_count in range(4):
                if gate_count:
                    node = source_count + gate_count - 1
                    frontier = [prefix + (gate,) for prefix in frontier
                                for gate in gate_choices(node)]
                for gates in frontier:
                    replay(bits, gates, counts)
    ordered = " ".join(f"{key}={counts[key]}" for key in sorted(counts))
    print("PASS " + ordered)


if __name__ == "__main__":
    main()
