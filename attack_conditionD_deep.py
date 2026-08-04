"""Deeper Condition-D hunt: larger/deeper circuits, OR-step certificates only.

Also prints one concrete instance demonstrating that the LITERAL Case B
certificate displayed in PROOF.md is invalid, with full detail.
"""
from __future__ import annotations

import random
from collections import Counter

from attack_certificates import (
    RESULTS,
    VIOLATIONS,
    replay,
    check_lemma4,
    verify_certificate,
)
from attack_counterexample import my_ttc, my_ttc_rounds
from fanout import add_relay, connect_or_rails, _disjoint_union, _source
from reduction import gate_inputs


def main():
    rng = random.Random(31337)
    for t in range(220):
        s = rng.randint(1, 6)
        ng = rng.randint(8, 22)
        bits = [bool(rng.getrandbits(1)) for _ in range(s)]
        # bias towards False values to hit cases B/C/D more often
        if rng.random() < 0.5:
            bits = [False] * s
        gates = []
        hub = rng.randrange(s)
        for gi in range(ng):
            k = s + gi
            r = rng.random()
            if r < 0.25:
                gates.append(("not", rng.randrange(k)))
            elif r < 0.55:
                a = hub if rng.random() < 0.4 else rng.randrange(k)
                gates.append(("or", a, rng.randrange(k)))
            else:
                # deep chaining
                lo = max(0, k - 3)
                gates.append(("or", rng.randrange(lo, k), rng.randrange(k)))
        replay(bits, gates, f"deep-{t}", check_relays=False)

    # extreme staggered case-B/D: true-early vs false-very-deep
    for depth in (20, 30):
        gates = [("or", 1, 1)]
        for i in range(depth - 1):
            gates.append(("or", 2 + i, 2 + i))
        deep = 2 + depth - 1
        gates.append(("or", 0, deep))    # case B, p2 huge
        gates.append(("or", deep, 0))    # needs outdeg: deep used twice, 0 twice
        replay((True, False), gates, f"extreme-stagger-{depth}", check_relays=False)

    print("==== DEEP RESULTS ====")
    for k in sorted(RESULTS):
        print(f"  {k}: {RESULTS[k]}")
    cond_d = [v for v in VIOLATIONS if v[0] == "CONDITION-D-VIOLATION"]
    other_max = [v for v in VIOLATIONS if "max" in v[1]] if VIOLATIONS else []
    print(f"condition-D violations: {len(cond_d)}")
    print(f"max-reading cert failures: {len(other_max)}")

    # ---- minimal concrete literal-Case-B failure, spelled out ----
    print("\n==== MINIMAL LITERAL CASE-B FAILURE ====")
    bits = (True, False)
    gates = [("or", 1, 1), ("or", 0, 2)]   # node2=or(F,F)=F ; node3=or(T,F) CASE B
    # replay by hand up to the second OR
    source_count = 2
    outdeg = [0] * 4
    for g in gates:
        for p in gate_inputs(g):
            outdeg[p] += 1
    from collections import deque
    prefs, source_outputs = _disjoint_union([_source(b) for b in bits])
    outputs = list(source_outputs)
    values = list(bits)
    avail = [deque() for _ in range(4)]
    for node in range(source_count):
        for _ in range(outdeg[node]):
            prefs, rail = add_relay(prefs, outputs[node])
            avail[node].append(rail)
    for gi, g in enumerate(gates[:-1]):
        node = source_count + gi
        L = avail[g[1]].popleft(); R = avail[g[2]].popleft()
        prefs, out = connect_or_rails(prefs, L, R)
        outputs.append(out); values.append(values[g[1]] or values[g[2]])
        for _ in range(outdeg[node]):
            prefs, rail = add_relay(prefs, out)
            avail[node].append(rail)
    # final OR: case B
    g = gates[-1]
    L = avail[g[1]].popleft(); R = avail[g[2]].popleft()
    M = prefs
    sigma, rounds = my_ttc_rounds(M)
    Mp, comb = connect_or_rails(M, L, R)
    r1, l1 = L; r2, l2 = R
    blk_of = {a: i for i, b in enumerate(rounds) for a in b}
    p1, p2 = blk_of[l1], blk_of[l2]
    print(f"market size n={len(M)}; rails L=(r1={r1},l1={l1}) R=(r2={r2},l2={l2}); combiner g={comb}")
    print(f"x1={values[g[1]]} x2={values[g[2]]}  canonical rounds of M: {rounds}")
    print(f"p1=block(l1)={p1}  p2=block(l2)={p2}  (p2 > p1: literal insert after p1 is too early)")
    sp = list(sigma); sp.append(comb); sp = tuple(sp)
    bl = [list(b) for b in rounds]
    bl[p2].remove(l2)
    literal_cert = bl[: p1 + 1] + [[comb], [l2]] + bl[p1 + 1 :]
    ok, fails = verify_certificate(Mp, sp, literal_cert)
    print(f"literal certificate valid? {ok}; failures: {fails}")
    bl2 = [list(b) for b in rounds]
    bl2[p2].remove(l2)
    m = max(p1, p2)
    max_cert = bl2[: m + 1] + [[comb], [l2]] + bl2[m + 1 :]
    ok2, fails2 = verify_certificate(Mp, sp, max_cert)
    print(f"max-reading certificate valid? {ok2}; failures: {fails2}")
    print(f"TTC(M+) == lemma-4 sigma+? {my_ttc(Mp) == sp}")


if __name__ == "__main__":
    main()
