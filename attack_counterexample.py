"""ADVERSARIAL ATTACK 1: hunt a concrete counterexample to Theorem 2.

Independent of the repo's own verifiers:
  * my_ttc         -- a from-scratch TTC (different cycle-detection code path)
  * eval_circuit   -- from-scratch OR/NOT evaluator
  * strict-core-by-DEFINITION check (blocking-cycle criterion, all-weak + one-strict)
    including full uniqueness enumeration on tiny compiled markets.

Adversarial topologies: heavy fan-out stars, deep NOT chains, all-false OR cascades
(maximal Case-D deferral stacking), reconvergent diamonds, OR(u,u), fan-out off
combiners and off NOT-outputs (loads), ripple-carry adders vs Python arithmetic.
"""
from __future__ import annotations

import itertools
import random
import sys
from collections import deque

from reduction import compile_or_not_dag, translate_general_circuit, evaluate_general


# ---------- independent TTC ----------

def my_ttc_rounds(prefs):
    n = len(prefs)
    alive = [True] * n
    sigma = [None] * n
    rounds = []
    left = n
    while left:
        point = {}
        for i in range(n):
            if alive[i]:
                for h in prefs[i]:
                    if alive[h]:
                        point[i] = h
                        break
        this_round = []
        color = {i: 0 for i in point}
        for s in point:
            if color[s]:
                continue
            stack = []
            cur = s
            while color.get(cur, 2) == 0:
                color[cur] = 1
                stack.append(cur)
                cur = point[cur]
            if color.get(cur) == 1:
                idx = stack.index(cur)
                this_round.extend(stack[idx:])
            for a in stack:
                color[a] = 2
        if not this_round:
            raise RuntimeError("functional graph without a cycle")
        for a in this_round:
            sigma[a] = point[a]
            alive[a] = False
        left -= len(this_round)
        rounds.append(sorted(this_round))
    return tuple(sigma), rounds


def my_ttc(prefs):
    return my_ttc_rounds(prefs)[0]


def eval_circuit(bits, gates):
    vals = list(bits)
    for g in gates:
        if g[0] == "not":
            vals.append(not vals[g[1]])
        else:
            vals.append(vals[g[1]] or vals[g[2]])
    return vals


# ---------- strict core BY DEFINITION (blocking-cycle criterion) ----------

def in_strict_core_def(prefs, sigma):
    """sigma is in the strict core iff no trade cycle exists in which every member
    weakly prefers the received endowment and at least one strictly prefers it."""
    n = len(prefs)
    rank = [[0] * n for _ in range(n)]
    for i, row in enumerate(prefs):
        for p, h in enumerate(row):
            rank[i][h] = p
    weak = [[rank[i][j] <= rank[i][sigma[i]] for j in range(n)] for i in range(n)]
    strictp = [[rank[i][j] < rank[i][sigma[i]] for j in range(n)] for i in range(n)]
    reach = {}

    def reachable_from(a):
        if a in reach:
            return reach[a]
        seen = {a}
        q = deque([a])
        while q:
            x = q.popleft()
            for y in range(n):
                if weak[x][y] and y not in seen:
                    seen.add(y)
                    q.append(y)
        reach[a] = seen
        return seen

    for u in range(n):
        for v in range(n):
            if strictp[u][v] and u in reachable_from(v):
                return False
    return True


def strict_core_all(prefs):
    n = len(prefs)
    return [s for s in itertools.permutations(range(n)) if in_strict_core_def(prefs, s)]


# ---------- the checker ----------

FAILURES = []


def check(bits, gates, label, core_check="auto"):
    prefs, gate_outputs, their_values, their_sigma = compile_or_not_dag(bits, gates)
    sigma = my_ttc(prefs)
    vals = eval_circuit(bits, gates)
    s = len(bits)
    if tuple(their_values) != tuple(vals):
        FAILURES.append(("value-bookkeeping", label, bits, gates))
    if sigma != tuple(their_sigma):
        FAILURES.append(("allocation-vs-predicted", label, bits, gates, sigma, their_sigma))
    for g, agent in enumerate(gate_outputs):
        if (sigma[agent] == agent) != vals[s + g]:
            FAILURES.append(("RETENTION-BIT-MISMATCH", label, bits, gates, g, agent,
                             vals[s + g], sigma[agent]))
    n = len(prefs)
    if core_check == "unique" or (core_check == "auto" and n <= 7):
        core = strict_core_all(prefs)
        if core != [sigma]:
            FAILURES.append(("STRICT-CORE-NOT-UNIQUE-TTC", label, bits, gates, core, sigma))
    elif core_check == "member" or (core_check == "auto" and n <= 40):
        if not in_strict_core_def(prefs, sigma):
            FAILURES.append(("TTC-NOT-IN-STRICT-CORE", label, bits, gates))
    return len(prefs)


def main():
    total = 0
    largest = 0

    # --- exhaustive: 1 source, up to 4 gates (beyond repo's own exhaustive for s=1) ---
    def gate_choices(k):
        return [("not", u) for u in range(k)] + [("or", u, v) for u in range(k) for v in range(k)]

    for bits in ((False,), (True,)):
        frontier = [()]
        topos = [()]
        for gi in range(4):
            frontier = [p + (g,) for p in frontier for g in gate_choices(1 + gi)]
            topos.extend(frontier)
        for topo in topos:
            largest = max(largest, check(bits, topo, "exh-s1", core_check="auto"))
            total += 1
    print(f"exhaustive s=1 g<=4 done, total={total}", flush=True)

    # --- exhaustive: 2 sources, up to 3 gates, with FULL strict-core uniqueness on n<=7 ---
    for bits in itertools.product((False, True), repeat=2):
        frontier = [()]
        topos = [()]
        for gi in range(3):
            frontier = [p + (g,) for p in frontier for g in gate_choices(2 + gi)]
            topos.extend(frontier)
        for topo in topos:
            largest = max(largest, check(bits, topo, "exh-s2", core_check="auto"))
            total += 1
    print(f"exhaustive s=2 g<=3 done, total={total}", flush=True)

    # --- adversarial family 1: heavy fan-out star (one node feeds up to 40 gates) ---
    for bit in (False, True):
        for d in (5, 10, 20):
            gates = [("or", 0, 0)] * d          # fan-out(source 0) = 2d
            check((bit,), gates, f"star-or00-d{d}", core_check="member")
            gates = [("not", 0)] * d            # fan-out via NOTs
            check((bit,), gates, f"star-not0-d{d}", core_check="member")
            total += 2

    # --- adversarial family 2: deep NOT chains, then an OR at the end ---
    for bit in (False, True):
        for depth in (7, 31, 64, 129):
            gates = [("not", i) for i in range(depth)]
            gates.append(("or", depth, depth - 1))   # OR of last two chain nodes
            check((bit,), gates, f"notchain-d{depth}", core_check="member")
            total += 1

    # --- adversarial family 3: ALL-FALSE OR cascade (stacked Case-D deferrals) ---
    for depth in (5, 10, 20, 35):
        gates = [("or", i, i) for i in range(depth)]
        check((False,), gates, f"allfalse-cascade-d{depth}", core_check="member")
        total += 1
    # all-false binary tree over 8 false sources
    src = 8
    gates = []
    layer = list(range(src))
    while len(layer) > 1:
        nxt = []
        for a, b in zip(layer[::2], layer[1::2]):
            gates.append(("or", a, b))
            nxt.append(src + len(gates) - 1)
        layer = nxt
    check((False,) * src, gates, "allfalse-tree-8", core_check="member")
    total += 1

    # --- adversarial family 4: reconvergent diamonds with mixed parity ---
    for bit in (False, True):
        for depth in (4, 16, 48):
            gates = []
            out = 0
            for _ in range(depth):
                neg = 1 + len(gates)
                gates.append(("not", out))
                orx = 1 + len(gates)
                gates.append(("or", out, neg))
                out = orx
            check((bit,), gates, f"reconv-d{depth}", core_check="member")
            total += 1

    # --- adversarial family 5: fan-out off a combiner and off a NOT output ---
    for bits in itertools.product((False, True), repeat=2):
        gates = [("or", 0, 1)]                    # node 2 = combiner
        gates += [("not", 2)] * 6                 # heavy fanout off combiner
        gates += [("or", 3, 4), ("or", 5, 6)]     # consume NOT outputs (loads)
        gates += [("not", 9), ("or", 10, 8)]      # fanout off loads again
        check(bits, gates, "combiner-fanout", core_check="member")
        total += 1

    # --- random fuzz: heavier fan-out bias than the repo's own tests ---
    rng = random.Random(0xA77AC7)
    for t in range(4000):
        s = rng.randint(1, 5)
        ng = rng.randint(1, 14)
        bits = [bool(rng.getrandbits(1)) for _ in range(s)]
        gates = []
        hub = rng.randrange(s)  # a hub node reused often -> heavy fanout
        for gi in range(ng):
            k = s + gi
            r = rng.random()
            if r < 0.3:
                gates.append(("not", hub if rng.random() < 0.5 else rng.randrange(k)))
            else:
                a = hub if rng.random() < 0.45 else rng.randrange(k)
                b = rng.randrange(k)
                gates.append(("or", a, b))
        largest = max(largest, check(bits, gates, f"fuzz-{t}",
                                     core_check="member" if t % 25 == 0 else "none"))
        total += 1
    print(f"fuzz done, total={total}", flush=True)

    # --- ripple-carry adders via the AND translation, vs Python arithmetic ---
    def adder_circuit(width):
        # sources: a0..aw-1, b0..bw-1  (no explicit cin)
        s = 2 * width
        gates = []

        def node_or(a, b):
            gates.append(("or", a, b)); return s + len(gates) - 1

        def node_and(a, b):
            gates.append(("and", a, b)); return s + len(gates) - 1

        def node_not(a):
            gates.append(("not", a)); return s + len(gates) - 1

        def node_xor(a, b):
            return node_and(node_or(a, b), node_not(node_and(a, b)))

        carry = None
        sums = []
        for i in range(width):
            a, b = i, width + i
            x = node_xor(a, b)
            if carry is None:
                sums.append(x)
                carry = node_and(a, b)
            else:
                sums.append(node_xor(x, carry))
                carry = node_or(node_and(a, b), node_and(x, carry))
        sums.append(carry)
        return gates, sums

    for width, n_asg in ((2, None), (4, 40)):
        gates, sum_nodes = adder_circuit(width)
        translated, orig_out = translate_general_circuit(2 * width, gates)
        if n_asg is None:
            assignments = list(itertools.product((False, True), repeat=2 * width))
        else:
            r2 = random.Random(width * 999)
            assignments = [tuple(bool(r2.getrandbits(1)) for _ in range(2 * width))
                           for _ in range(n_asg)]
        for bits in assignments:
            prefs, t_outputs, t_values, _ = compile_or_not_dag(list(bits), translated)
            sigma = my_ttc(prefs)
            a = sum(bits[i] << i for i in range(width))
            b = sum(bits[width + i] << i for i in range(width))
            want = a + b
            got = 0
            gvals = evaluate_general(bits, gates)
            for k, node in enumerate(sum_nodes):
                tnode = orig_out[node - 2 * width]
                agent = t_outputs[tnode - 2 * width]
                bitval = sigma[agent] == agent
                if bitval != gvals[node]:
                    FAILURES.append(("ADDER-NODE-MISMATCH", width, bits, k))
                got |= int(bitval) << k
            if got != want:
                FAILURES.append(("ADDER-SUM-MISMATCH", width, bits, a, b, got, want))
            largest = max(largest, len(prefs))
            total += 1
    print(f"adders done, total={total}", flush=True)

    print(f"\nTOTAL markets checked: {total}   largest market: {largest}")
    if FAILURES:
        print(f"FAILURES: {len(FAILURES)}")
        for f in FAILURES[:10]:
            print("  ", f)
        sys.exit(1)
    print("NO COUNTEREXAMPLE FOUND: retention bit == circuit value in every instance;")
    print("TTC output verified against strict-core-by-definition (uniqueness on n<=7,")
    print("membership via blocking-cycle criterion on larger samples).")


if __name__ == "__main__":
    main()
