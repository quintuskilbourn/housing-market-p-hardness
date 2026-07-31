"""THE decisive soundness test for the claimed P-hardness reduction.

A reduction only proves hardness if the reduction itself is EASY. The fatal failure mode
would be a compiler that evaluates the circuit while building the market and bakes the
answer in -- then the market is trivial and nothing is proved.

Test: fix a circuit topology, compile it under EVERY input assignment, and compare the
emitted markets. Every source gadget is 2 agents regardless of its bit (per the compiler's
own size contract), so indices align. If the reduction is oblivious, the markets must be
IDENTICAL outside the source gadgets -- the wiring cannot depend on any intermediate gate
value, only on topology. That makes the market emittable by a local/NC circuit, and forces
the actual computation to happen inside TTC.

Also scale-tests deep circuits, which is where a formula-only (NC^1) construction would
give itself away.
"""
from __future__ import annotations

import itertools
import random
import sys

from reduction import compile_or_not_dag  # noqa: E402
from verify_reduction import ttc_scratch, eval_circuit  # noqa: E402


def obliviousness_test(rng, rounds=60):
    """Markets for the same topology under different inputs must agree off the sources."""
    violations = checked = 0
    for _ in range(rounds):
        n_sources = rng.randint(2, 4)
        n_gates = rng.randint(3, 7)
        gates = []
        for idx in range(n_gates):
            avail = n_sources + idx
            if rng.random() < 0.35:
                gates.append(("not", rng.randrange(avail)))
            else:
                gates.append(("or", rng.randrange(avail), rng.randrange(avail)))

        markets = {}
        for bits in itertools.product([False, True], repeat=n_sources):
            prefs, gate_outputs, _v, _s = compile_or_not_dag(list(bits), gates)
            markets[bits] = (prefs, gate_outputs)

        ref_bits = next(iter(markets))
        ref_prefs, ref_out = markets[ref_bits]
        tail = 2 * n_sources                      # source gadgets occupy the first 2 each
        for bits, (prefs, gate_out) in markets.items():
            checked += 1
            if len(prefs) != len(ref_prefs) or gate_out != ref_out:
                violations += 1
                print(f"  STRUCTURE DIFFERS bits={bits} vs {ref_bits}")
                continue
            if prefs[tail:] != ref_prefs[tail:]:
                violations += 1
                if violations <= 3:
                    for a in range(tail, len(prefs)):
                        if prefs[a] != ref_prefs[a]:
                            print(f"  WIRING DEPENDS ON INPUT at agent {a}: "
                                  f"{bits}->{prefs[a]}  {ref_bits}->{ref_prefs[a]}")
                            break
    return violations, checked


def scale_test(rng, sizes=(10, 25, 50, 100)):
    """Deep, wide circuits -- correctness plus the linear size contract."""
    rows = []
    for n_gates in sizes:
        n_sources = 4
        gates = []
        for idx in range(n_gates):
            avail = n_sources + idx
            if rng.random() < 0.3:
                gates.append(("not", rng.randrange(avail)))
            else:
                # bias towards recent nodes to build DEPTH, not a shallow fan-in tree
                lo = max(0, avail - 3)
                gates.append(("or", rng.randrange(lo, avail), rng.randrange(avail)))
        bits = [rng.random() < 0.5 for _ in range(n_sources)]
        prefs, gate_outputs, _v, _s = compile_or_not_dag(bits, gates)
        sigma = ttc_scratch(prefs)
        vals = eval_circuit(bits, gates)
        bad = sum((sigma[a] == a) != vals[n_sources + g]
                  for g, a in enumerate(gate_outputs))
        # circuit depth
        depth = [0] * (n_sources + n_gates)
        for g, gate in enumerate(gates):
            ins = gate[1:] if gate[0] == "not" else (gate[1], gate[2])
            depth[n_sources + g] = 1 + max(depth[i] for i in ins)
        rows.append((n_gates, max(depth), len(prefs), bad))
    return rows


def main() -> None:
    rng = random.Random(20260728)

    print("=== OBLIVIOUSNESS: does the emitted market depend on intermediate values? ===")
    viol, checked = obliviousness_test(rng)
    print(f"markets compared: {checked}   input-dependent-wiring violations: {viol}")
    print("  -> reduction is OBLIVIOUS (topology-only wiring)" if viol == 0
          else "  -> REDUCTION PEEKS AT THE ANSWER - hardness claim is INVALID")

    print("\n=== SCALE: deep circuits, correctness + size ===")
    print(f"{'gates':>7} {'depth':>7} {'agents':>8} {'wrong':>7}")
    rows = scale_test(rng)
    for n_gates, depth, agents, bad in rows:
        print(f"{n_gates:>7} {depth:>7} {agents:>8} {bad:>7}")
    scale_bad = sum(r[3] for r in rows)

    ok = viol == 0 and scale_bad == 0
    print("\nVERDICT:", "REDUCTION IS SOUND AND OBLIVIOUS" if ok else "PROBLEM - see above")


if __name__ == "__main__":
    main()
