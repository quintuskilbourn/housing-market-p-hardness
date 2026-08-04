"""Cycle 128: an indexed logspace transducer for the TTC circuit market.

For an OR/NOT DAG and input bits, ``IndexedMarket.house(agent, position)``
returns one output symbol of ``compile_or_not_dag`` without constructing any
preference row, edit schedule, outdegree table, fanout queue, or node table.
All topology queries are answered by rescanning the read-only gate list with
integer counters.

The implementation is intentionally time-inefficient: it selects the requested
house by counting its predecessors in the final row.  This makes the space
bound transparent.  At every point it retains only a constant number of agent,
house, node, port, and occurrence indices, each bounded by the output size.
"""
from __future__ import annotations

import argparse
import itertools
import random
from collections.abc import Iterator, Sequence
from functools import cmp_to_key

from reduction import MixedGate, compile_or_not_dag, gate_inputs


class IndexedMarket:
    """Read-only indexed access to the compiled market.

    ``bits`` and ``gates`` model the transducer's read-only input tapes.  The
    object stores no circuit-sized derived data.
    """

    def __init__(
        self, bits: Sequence[bool], gates: Sequence[MixedGate]
    ) -> None:
        if not bits:
            raise ValueError("at least one source is required")
        self.bits = bits
        self.gates = gates
        source_count = len(bits)
        for gate_index, gate in enumerate(gates):
            node = source_count + gate_index
            if gate[0] not in ("not", "or"):
                raise ValueError("only OR/NOT gates are accepted")
            for predecessor in gate_inputs(gate):
                if not 0 <= predecessor < node:
                    raise ValueError("gate inputs must precede the gate")

    @property
    def source_count(self) -> int:
        return len(self.bits)

    @property
    def node_count(self) -> int:
        return self.source_count + len(self.gates)

    def outdegree(self, node: int) -> int:
        """Count outgoing ports by one scan of the input."""
        result = 0
        for gate in self.gates:
            for predecessor in gate_inputs(gate):
                result += predecessor == node
        return result

    def preceding_edges(self, node: int) -> int:
        """Number of wires whose producer is a smaller-numbered node."""
        result = 0
        for gate in self.gates:
            for predecessor in gate_inputs(gate):
                result += predecessor < node
        return result

    def preceding_or_gates(self, node: int, *, include: bool) -> int:
        """Count OR nodes before ``node``, optionally including ``node``."""
        boundary = node - self.source_count
        result = 0
        for gate_index, gate in enumerate(self.gates):
            if gate_index > boundary or (
                gate_index == boundary and not include
            ):
                break
            result += gate[0] == "or"
        return result

    @property
    def size(self) -> int:
        edges = 0
        ors = 0
        for gate in self.gates:
            edges += len(gate_inputs(gate))
            ors += gate[0] == "or"
        return 2 * self.source_count + 2 * edges + ors

    def or_gate_house(self, node: int) -> int:
        gate_index = node - self.source_count
        if not 0 <= gate_index < len(self.gates):
            raise ValueError("node is not a gate")
        if self.gates[gate_index][0] != "or":
            raise ValueError("node is not an OR gate")
        return (
            2 * self.source_count
            + 2 * self.preceding_edges(node)
            + self.preceding_or_gates(node, include=False)
        )

    def relay_start(self, node: int) -> int:
        """ID of the first relay allocated to ``node``."""
        include = (
            node >= self.source_count
            and self.gates[node - self.source_count][0] == "or"
        )
        return (
            2 * self.source_count
            + 2 * self.preceding_edges(node)
            + self.preceding_or_gates(node, include=include)
        )

    def relay(self, node: int, occurrence: int) -> tuple[int, int]:
        if not 0 <= occurrence < self.outdegree(node):
            raise ValueError("bad outgoing occurrence")
        relay = self.relay_start(node) + 2 * occurrence
        return relay, relay + 1

    def input_occurrence(self, gate_index: int, port: int) -> int:
        """Ordinal of one input port among its producer's outgoing ports."""
        gate = self.gates[gate_index]
        inputs = gate_inputs(gate)
        if not 0 <= port < len(inputs):
            raise ValueError("bad gate port")
        producer = inputs[port]
        occurrence = 0
        for earlier_index, earlier_gate in enumerate(self.gates):
            if earlier_index > gate_index:
                break
            for earlier_port, predecessor in enumerate(
                gate_inputs(earlier_gate)
            ):
                if earlier_index == gate_index and earlier_port >= port:
                    return occurrence
                occurrence += predecessor == producer
        raise AssertionError("unreachable port scan")

    def input_rail(self, gate_index: int, port: int) -> tuple[int, int]:
        producer = gate_inputs(self.gates[gate_index])[port]
        return self.relay(
            producer, self.input_occurrence(gate_index, port)
        )

    def node_output(self, node: int) -> int:
        if not 0 <= node < self.node_count:
            raise ValueError("bad node")
        if node < self.source_count:
            return 2 * node
        gate_index = node - self.source_count
        gate = self.gates[gate_index]
        if gate[0] == "or":
            return self.or_gate_house(node)
        return self.input_rail(gate_index, 0)[1]

    def birth(self, agent: int) -> tuple[str, tuple[int, ...]]:
        """Return the constant-size descriptor of ``agent``'s initial row."""
        if not 0 <= agent < self.size:
            raise ValueError("bad agent")
        if agent < 2 * self.source_count:
            return "source", (agent // 2,)

        for node in range(self.node_count):
            if node >= self.source_count:
                gate_index = node - self.source_count
                if self.gates[gate_index][0] == "or":
                    gate = self.or_gate_house(node)
                    if agent == gate:
                        left_load = self.input_rail(gate_index, 0)[1]
                        return "or", (gate, left_load)
            start = self.relay_start(node)
            degree = self.outdegree(node)
            if start <= agent < start + 2 * degree:
                occurrence = (agent - start) // 2
                relay = start + 2 * occurrence
                output = self.node_output(node)
                if agent == relay:
                    return "relay", (relay, output)
                return "load", (relay,)
        raise AssertionError("agent has no construction birth")

    def base_key(self, agent: int, house: int) -> int:
        """Tabulated key for ``agent``'s row at its construction birth."""
        kind, data = self.birth(agent)
        if kind == "source":
            source = data[0]
            first, second = 2 * source, 2 * source + 1
            own_first = bool(self.bits[source])
            top = agent if own_first else first + second - agent
            if house == top:
                return 0
            if house in (first, second):
                return 1
            return 2 + house

        if kind == "relay":
            relay, output = data
            load = relay + 1
            if house == output:
                return 0
            if house == load:
                return 1
            if house == relay:
                return 2
            return 3 + house

        if kind == "load":
            relay = data[0]
            load = relay + 1
            if house == relay:
                return 0
            if house == load:
                return 1
            return 2 + house

        gate, left_load = data
        if house == left_load:
            return 0
        if house == gate:
            return 1
        return 2 + house

    def base_precedes(self, agent: int, left: int, right: int) -> bool:
        """Compare houses in the row at the instant ``agent`` was born."""
        return self.base_key(agent, left) < self.base_key(agent, right)

    @staticmethod
    def _apply_reverse_edit(
        left: int,
        right: int,
        kind: str,
        house: int,
        anchor: int = -1,
    ) -> tuple[int, int, bool | None]:
        """Undo one edit symbolically, or decide the comparison."""
        if house not in (left, right):
            return left, right, None
        moved_left = house == left
        if kind == "append":
            return left, right, not moved_left
        if moved_left:
            if right == anchor:
                return left, right, kind == "before"
            left = anchor
        else:
            if left == anchor:
                return left, right, kind == "after"
            right = anchor
        return left, right, None

    def reverse_edits(
        self, agent: int
    ) -> Iterator[tuple[str, int, int]]:
        """Enumerate this row's edits newest-first using only input scans."""
        for node in range(self.node_count - 1, -1, -1):
            start = self.relay_start(node)
            for occurrence in range(self.outdegree(node) - 1, -1, -1):
                relay = start + 2 * occurrence
                load = relay + 1
                if agent < relay:
                    yield "append", load, -1
                    output = self.node_output(node)
                    if agent == output:
                        yield "append", relay, -1
                    else:
                        yield "before", relay, output

            if node < self.source_count:
                continue
            gate_index = node - self.source_count
            if self.gates[gate_index][0] != "or":
                continue
            gate = self.or_gate_house(node)
            if agent >= gate:
                continue
            left_relay, left_load = self.input_rail(gate_index, 0)
            right_relay, right_load = self.input_rail(gate_index, 1)
            if agent == right_load:
                yield "after", gate, right_relay
            if agent == left_load:
                yield "after", right_load, left_relay
            yield "append", gate, -1

    def precedes(self, agent: int, left: int, right: int) -> bool:
        if left == right:
            return False
        for kind, house, anchor in self.reverse_edits(agent):
            left, right, answer = self._apply_reverse_edit(
                left, right, kind, house, anchor
            )
            if answer is not None:
                return answer
        return self.base_precedes(agent, left, right)

    def key(self, agent: int, house: int) -> int:
        """Return the zero-based final sort key (rank) of ``house``."""
        n = self.size
        if not 0 <= agent < n or not 0 <= house < n:
            raise ValueError("key index outside market")
        rank = 0
        for other in range(n):
            rank += self.precedes(agent, other, house)
        return rank

    def house(self, agent: int, position: int) -> int:
        """Return the requested output symbol of the preference table."""
        n = self.size
        if not 0 <= agent < n or not 0 <= position < n:
            raise ValueError("output index outside market")
        for candidate in range(n):
            if self.key(agent, candidate) == position:
                return candidate
        raise AssertionError("comparison relation is not a total order")


def check(
    bits: Sequence[bool],
    gates: Sequence[MixedGate],
    label: str,
    *,
    all_keys: bool,
) -> tuple[int, int, int, dict[str, int]]:
    expected, _, _, _ = compile_or_not_dag(bits, gates)
    indexed = IndexedMarket(bits, gates)
    if indexed.size != len(expected):
        raise AssertionError(f"size mismatch label={label}")
    cells = key_checks = 0
    role_checks: dict[str, int] = {}
    for agent, row in enumerate(expected):
        # Test the unary key itself, not merely the final selected house.
        # The default uses spread-out ranks plus the own-house rank to keep
        # the large stress suite fast; --all-keys covers every rank.
        positions: Sequence[int] | set[int]
        if all_keys:
            positions = range(indexed.size)
        else:
            positions = {
                0,
                indexed.size // 4,
                indexed.size // 2,
                (3 * indexed.size) // 4,
                indexed.size - 1,
                row.index(agent),
            }
        for position in positions:
            house = row[position]
            got = indexed.key(agent, house)
            key_checks += 1
            role = indexed.birth(agent)[0]
            if role == "source":
                role += "_output" if agent % 2 == 0 else "_auxiliary"
            elif role == "or":
                role = "combiner"
            role_checks[role] = role_checks.get(role, 0) + 1
            if got != position:
                raise AssertionError(
                    f"key mismatch label={label} agent={agent} "
                    f"house={house} actual={got} wanted={position}"
                )

        def compare(left: int, right: int) -> int:
            return -1 if indexed.precedes(agent, left, right) else 1

        actual = tuple(
            sorted(range(indexed.size), key=cmp_to_key(compare))
        )
        cells += indexed.size
        if actual != tuple(row):
            for position, (got, wanted) in enumerate(zip(actual, row)):
                if got != wanted:
                    raise AssertionError(
                        f"cell mismatch label={label} agent={agent} "
                        f"position={position} actual={got} wanted={wanted}"
                    )
            raise AssertionError(f"row-size mismatch label={label}")
    return indexed.size, cells, key_checks, role_checks


def gate_choices(nodes: int) -> tuple[MixedGate, ...]:
    return tuple(
        [("not", node) for node in range(nodes)]
        + [
            ("or", left, right)
            for left in range(nodes)
            for right in range(nodes)
        ]
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--random", type=int, default=1_000)
    parser.add_argument("--max-random-sources", type=int, default=9)
    parser.add_argument("--max-random-gates", type=int, default=16)
    parser.add_argument("--max-adversarial-depth", type=int, default=16)
    parser.add_argument("--seed", type=int, default=128)
    parser.add_argument("--skip-exhaustive", action="store_true")
    parser.add_argument("--all-keys", action="store_true")
    args = parser.parse_args()

    markets = cells = key_checks = largest = 0
    key_role_checks = {
        role: 0
        for role in (
            "source_output",
            "source_auxiliary",
            "relay",
            "load",
            "combiner",
        )
    }

    def add_role_checks(checked: dict[str, int]) -> None:
        for role, count in checked.items():
            key_role_checks[role] += count

    if not args.skip_exhaustive:
        for source_count in (1, 2):
            topologies: list[tuple[MixedGate, ...]] = [()]
            frontier: list[tuple[MixedGate, ...]] = [()]
            for gate_index in range(3):
                frontier = [
                    prefix + (gate,)
                    for prefix in frontier
                    for gate in gate_choices(source_count + gate_index)
                ]
                topologies.extend(frontier)
            for bits in itertools.product((False, True), repeat=source_count):
                for topology in topologies:
                    size, used, checked, checked_roles = check(
                        bits,
                        topology,
                        "exhaustive",
                        all_keys=args.all_keys,
                    )
                    markets += 1
                    cells += used
                    key_checks += checked
                    add_role_checks(checked_roles)
                    largest = max(largest, size)
    exhaustive = markets

    rng = random.Random(args.seed)
    for sample in range(args.random):
        source_count = rng.randint(1, args.max_random_sources)
        gate_count = rng.randint(1, args.max_random_gates)
        bits = tuple(
            bool(rng.getrandbits(1)) for _ in range(source_count)
        )
        gates: list[MixedGate] = []
        for gate_index in range(gate_count):
            nodes = source_count + gate_index
            if rng.getrandbits(1):
                gates.append(("not", rng.randrange(nodes)))
            else:
                gates.append(
                    ("or", rng.randrange(nodes), rng.randrange(nodes))
                )
        size, used, checked, checked_roles = check(
            bits,
            gates,
            f"random-{sample}",
            all_keys=args.all_keys,
        )
        markets += 1
        cells += used
        key_checks += checked
        add_role_checks(checked_roles)
        largest = max(largest, size)

    adversarial = 0
    for bit in (False, True):
        for depth in (
            item
            for item in (1, 2, 4, 8, 16)
            if item <= args.max_adversarial_depth
        ):
            gates = []
            output = 0
            for _ in range(depth):
                old_output = output
                negated = 1 + len(gates)
                gates.append(("not", old_output))
                output = 1 + len(gates)
                gates.append(("or", old_output, negated))
            size, used, checked, checked_roles = check(
                (bit,),
                gates,
                f"reconvergent-{depth}",
                all_keys=args.all_keys,
            )
            markets += 1
            adversarial += 1
            cells += used
            key_checks += checked
            add_role_checks(checked_roles)
            largest = max(largest, size)

    role_summary = ",".join(
        f"{role}:{key_role_checks[role]}" for role in key_role_checks
    )
    print(
        "INDEXED_LOGSPACE_TRANSDUCER"
        f" markets={markets}"
        f" exhaustive={exhaustive}"
        f" random={args.random}"
        f" adversarial={adversarial}"
        f" largest_market={largest}"
        f" cells={cells}"
        f" key_checks={key_checks}"
        f" key_role_checks={role_summary}"
        " mismatches=0"
    )


if __name__ == "__main__":
    main()
