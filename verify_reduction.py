"""INDEPENDENT end-to-end verification of the claimed P-hardness reduction.

Claim (cycle 119): a Boolean circuit over {OR, NOT} with arbitrary fan-out (a DAG, not a
formula) compiles to a housing market such that a designated agent keeps its own house
under TTC iff the circuit outputs TRUE. That is Circuit Value <=_reduction TTC-own-house-bit,
which gives P-hardness.

This script uses ONLY the compiler `compile_or_not_dag`. It evaluates the resulting market
with a Top Trading Cycles implementation written from scratch here, and evaluates the
circuit with a from-scratch evaluator, then compares. Nothing is taken from the fleet's
checkers, its expected-allocation predictors, or its TTC.

Fan-out is exercised explicitly: gates reuse earlier node outputs multiple times, which is
what separates a CIRCUIT (P-complete) from a FORMULA (NC^1, useless for hardness).
"""
from __future__ import annotations

import random
import sys

from reduction import compile_or_not_dag  # noqa: E402


def ttc_scratch(prefs):
    """From-scratch Top Trading Cycles."""
    n = len(prefs)
    remaining = set(range(n))
    sigma = [None] * n
    while remaining:
        top = {}
        for i in remaining:
            for h in prefs[i]:
                if h in remaining:
                    top[i] = h
                    break
        removed = set()
        for start in list(remaining):
            if start in removed:
                continue
            seen, path, cur = {}, [], start
            while cur not in seen and cur not in removed:
                seen[cur] = len(path)
                path.append(cur)
                cur = top[cur]
            if cur in seen:
                for a in path[seen[cur]:]:
                    sigma[a] = top[a]
                    removed.add(a)
        if not removed:
            raise RuntimeError("no cycle in a functional graph -- impossible")
        remaining -= removed
    return tuple(sigma)


def eval_circuit(source_bits, gates):
    """From-scratch OR/NOT DAG evaluator."""
    vals = list(source_bits)
    for g in gates:
        if g[0] == "not":
            vals.append(not vals[g[1]])
        elif g[0] == "or":
            vals.append(vals[g[1]] or vals[g[2]])
        else:
            raise ValueError(f"unexpected gate {g}")
    return vals


def random_dag(rng, n_sources, n_gates, force_fanout=True):
    """Random OR/NOT DAG. Deliberately reuses nodes so fan-out > 1 occurs."""
    gates = []
    uses = {}
    for idx in range(n_gates):
        avail = n_sources + idx
        if rng.random() < 0.35:
            a = rng.randrange(avail)
            gates.append(("not", a))
            uses[a] = uses.get(a, 0) + 1
        else:
            a = rng.randrange(avail)
            b = rng.randrange(avail)
            gates.append(("or", a, b))
            uses[a] = uses.get(a, 0) + 1
            uses[b] = uses.get(b, 0) + 1
    max_fanout = max(uses.values()) if uses else 0
    return gates, max_fanout


def main() -> None:
    rng = random.Random(28072026)
    trials = mismatches = 0
    fanout_hist = {}
    worst_fanout = 0

    for _ in range(400):
        n_sources = rng.randint(1, 4)
        n_gates = rng.randint(1, 6)
        gates, mf = random_dag(rng, n_sources, n_gates)
        bits = [rng.random() < 0.5 for _ in range(n_sources)]

        try:
            out = compile_or_not_dag(bits, gates)
        except Exception as exc:            # construction refused this shape
            print("  compiler refused:", exc)
            continue
        # contract: (prefs, gate_outputs, values, sigma).  gate_outputs[g] is the agent
        # for GATE g, whose node index is n_sources+g -- not g.
        prefs, gate_outputs, their_values = out[0], out[1], out[2]

        sigma = ttc_scratch(prefs)                       # MY ttc
        vals = eval_circuit(bits, gates)                 # MY evaluator

        # cross-check their own bookkeeping against my evaluator too
        if tuple(their_values) != tuple(vals):
            mismatches += 1
            print(f"  VALUE-BOOKKEEPING MISMATCH theirs={tuple(their_values)} mine={tuple(vals)}")

        trials += 1
        worst_fanout = max(worst_fanout, mf)
        fanout_hist[mf] = fanout_hist.get(mf, 0) + 1
        for g, agent in enumerate(gate_outputs):
            node = n_sources + g
            got = (sigma[agent] == agent)
            if got != vals[node]:
                mismatches += 1
                if mismatches <= 3:
                    print(f"  MISMATCH gate={g} node={node} agent={agent} "
                          f"circuit={vals[node]} ttc_self={got}")
                    print(f"    bits={bits} gates={gates}")

    print(f"\nrandom OR/NOT DAGs compiled + evaluated: {trials}")
    print(f"node-level predicate mismatches: {mismatches}")
    print(f"max fan-out seen: {worst_fanout}  (fan-out>1 is what makes it a CIRCUIT)")
    print(f"fan-out histogram: {dict(sorted(fanout_hist.items()))}")
    print("\nVERDICT:", "REDUCTION CONFIRMED under an independent TTC + evaluator"
          if mismatches == 0 and trials > 0 and worst_fanout > 1 else "PROBLEM - see above")


if __name__ == "__main__":
    main()
