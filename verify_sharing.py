"""THE circuit-vs-formula test.

If the construction quietly expanded shared subcircuits, the emitted market would be
exponential in circuit depth and the reduction would only prove NC^1-hardness -- which is
vacuous. This builds a "doubling" DAG: two nodes per layer, each layer reading BOTH nodes of
the previous layer, so the FORMULA size is 2^d while the CIRCUIT size is O(d).

If market size stays linear in d, sharing is genuine and the reduction really is from
Circuit Value.
"""
from __future__ import annotations

import sys

from reduction import compile_or_not_dag  # noqa: E402
from verify_reduction import ttc_scratch, eval_circuit  # noqa: E402


def doubling_dag(depth):
    """Layer i reads both nodes of layer i-1. Formula size 2^depth, circuit size O(depth)."""
    gates = []
    prev = (0, 1)
    for _ in range(depth):
        a = len(gates) + 2
        gates.append(("or", prev[0], prev[1]))
        b = len(gates) + 2
        gates.append(("not", prev[0]))
        prev = (a, b)
    return gates


def main() -> None:
    print(f"{'depth':>6} {'gates':>6} {'agents':>8} {'formula size':>14} {'wrong':>6}")
    linear = True
    prev_ratio = None
    total_bad = 0
    for d in [2, 4, 8, 12, 16, 20, 25, 30]:
        gates = doubling_dag(d)
        bits = [True, False]
        prefs, gate_outputs, _vals, _s = compile_or_not_dag(bits, gates)
        sigma = ttc_scratch(prefs)
        mine = eval_circuit(bits, gates)
        bad = sum((sigma[ag] == ag) != mine[2 + g] for g, ag in enumerate(gate_outputs))
        total_bad += bad
        print(f"{d:>6} {len(gates):>6} {len(prefs):>8} {2**d:>14} {bad:>6}")
        ratio = len(prefs) / len(gates)
        if prev_ratio is not None and ratio > prev_ratio * 1.2:
            linear = False
        prev_ratio = ratio

    print()
    ok = linear and total_bad == 0
    print("VERDICT:", "SHARING IS REAL -- market size linear in DAG size, so this is "
          "CIRCUITS not formulas" if ok
          else "PROBLEM: size grew super-linearly or outputs were wrong")


if __name__ == "__main__":
    main()
