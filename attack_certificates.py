"""ADVERSARIAL ATTACK 2: attack Lemma 2's and Lemma 4's round certificates directly.

For every relay extension and every OR extension performed during compilation, this
script constructs the EXACT certificate written down in PROOF.md's proofs (from the
canonical TTC round partition of the pre-extension market) and verifies Fact 2's two
certificate conditions on the post-extension market. Any Condition 2 failure caused
by a still-available deferred load house = a Condition D violation.

Case B ("x1=1, x2=0") is tested under BOTH readings of the proof text:
  literal : insert {g},{l2} after block p1  (the displayed certificate)
  max     : insert {g},{l2} after block max(p1,p2)  ("taking the later index")
"""
from __future__ import annotations

import itertools
import random
import sys
from collections import deque, Counter

from fanout import add_relay, connect_or_rails, _disjoint_union, _source
from reduction import gate_inputs
from attack_counterexample import my_ttc, my_ttc_rounds


RESULTS = Counter()
VIOLATIONS = []


def verify_certificate(prefs, sigma, blocks):
    """Fact 2 conditions. Returns (ok, failures). failures lists
    (stage, agent, assigned, better_available_houses)."""
    n = len(prefs)
    flat = sorted(a for b in blocks for a in b)
    if flat != list(range(n)):
        return False, [("not-a-partition",)]
    remaining = set(range(n))
    fails = []
    for s, b in enumerate(blocks):
        bs = set(b)
        if {sigma[i] for i in b} != bs:
            fails.append((s, None, "cond1", sorted(bs)))
        for i in b:
            better = []
            for h in prefs[i]:
                if h == sigma[i]:
                    break
                if h in remaining:
                    better.append(h)
            if better:
                fails.append((s, i, sigma[i], better))
        remaining -= bs
    return not fails, fails


# ---------- Lemma 2 certificate ----------

def check_lemma2(M, out, Mp):
    sigma, rounds = my_ttc_rounds(M)
    n = len(M)
    r, l = n, n + 1
    blk_of = {a: idx for idx, b in enumerate(rounds) for a in b}
    c = sigma.index(out)
    bl = [list(b) for b in rounds]
    if c == out:
        sp = tuple(sigma) + (l, r)
        s_star = blk_of[out]
        cert = bl[: s_star + 1] + [[r, l]] + bl[s_star + 1 :]
    else:
        spl = list(sigma)
        spl[c] = r
        spl.extend((out, l))
        sp = tuple(spl)
        s_star = blk_of[out]
        cert = bl[:s_star] + [bl[s_star] + [r]] + [[l]] + bl[s_star + 1 :]
    ok, fails = verify_certificate(Mp, sp, cert)
    RESULTS["lemma2_checked"] += 1
    if not ok:
        RESULTS["lemma2_cert_FAIL"] += 1
        VIOLATIONS.append(("LEMMA2-CERT", out, fails[:3]))
    if my_ttc(Mp) != sp:
        RESULTS["lemma2_statement_FAIL"] += 1
        VIOLATIONS.append(("LEMMA2-STATEMENT", out))


# ---------- Lemma 4 certificates ----------

def check_lemma4(M, left, right, x1, x2, Mp, g, label):
    r1, l1 = left
    r2, l2 = right
    sigma, rounds = my_ttc_rounds(M)
    # F1 sanity: x_k == not beta(l_k)
    assert (sigma[l1] != l1) == x1, "F1 broken for left rail"
    assert (sigma[l2] != l2) == x2, "F1 broken for right rail"
    sp = list(sigma)
    if x1 or x2:
        sp.append(g)
    else:
        sp[l1] = l2
        sp[l2] = g
        sp.append(l1)
    sp = tuple(sp)
    actual = my_ttc(Mp)
    RESULTS["lemma4_checked"] += 1
    RESULTS[f"lemma4_case_{int(x1)}{int(x2)}"] += 1
    if actual != sp:
        RESULTS["lemma4_statement_FAIL"] += 1
        VIOLATIONS.append(("LEMMA4-STATEMENT", label, x1, x2))
        return

    blk_of = {a: idx for idx, b in enumerate(rounds) for a in b}

    def build(reading):
        bl = [list(b) for b in rounds]
        if x1 and x2:
            return bl + [[g]], []
        if x1 and not x2:
            p1, p2 = blk_of[l1], blk_of[l2]
            m = p1 if reading == "literal" else max(p1, p2)
            bl[p2].remove(l2)
            return bl[: m + 1] + [[g], [l2]] + bl[m + 1 :], [(l2, p2, m)]
        if (not x1) and x2:
            p1, p2 = blk_of[l1], blk_of[l2]
            c1 = sigma.index(r1)
            m = max(blk_of[c1], p2)
            bl[p1].remove(l1)
            return bl[: m + 1] + [[l1], [g]] + bl[m + 1 :], [(l1, p1, m)]
        p1, p2 = blk_of[l1], blk_of[l2]
        m = max(p1, p2)
        bl[p1].remove(l1)
        bl[p2].remove(l2)
        return bl[: m + 1] + [[l1, l2, g]] + bl[m + 1 :], [(l1, p1, m), (l2, p2, m)]

    readings = ("literal", "max") if (x1 and not x2) else ("max",)
    for reading in readings:
        cert, deferred = build(reading)
        ok, fails = verify_certificate(Mp, sp, cert)
        key = f"case{int(x1)}{int(x2)}_{reading}"
        RESULTS[f"cert_{key}_checked"] += 1
        if ok:
            continue
        RESULTS[f"cert_{key}_FAIL"] += 1
        deferred_houses = {d[0] for d in deferred}
        cond_d = any(
            f[1] is not None and set(f[3]) & deferred_houses for f in fails
        )
        tag = "CONDITION-D-VIOLATION" if cond_d else "CERT-FAIL-OTHER"
        RESULTS[f"{tag}_{key}"] += 1
        VIOLATIONS.append((tag, key, label, x1, x2, deferred, fails[:3]))


# ---------- compile replay with hooks ----------

def replay(bits, gates, label, check_relays=True):
    source_count = len(bits)
    node_count = source_count + len(gates)
    outdeg = [0] * node_count
    for gate in gates:
        for p in gate_inputs(gate):
            outdeg[p] += 1
    prefs, source_outputs = _disjoint_union([_source(b) for b in bits])
    outputs = list(source_outputs)
    values = list(bits)
    avail = [deque() for _ in range(node_count)]

    def fanout(node):
        nonlocal prefs
        for _ in range(outdeg[node]):
            base = prefs
            out = outputs[node]
            prefs, rail = add_relay(prefs, out)
            if check_relays:
                check_lemma2(base, out, prefs)
            avail[node].append(rail)

    for node in range(source_count):
        fanout(node)
    for gi, gate in enumerate(gates):
        node = source_count + gi
        if gate[0] == "not":
            _r, out = avail[gate[1]].popleft()
            val = not values[gate[1]]
        else:
            L = avail[gate[1]].popleft()
            R = avail[gate[2]].popleft()
            base = prefs
            prefs, out = connect_or_rails(prefs, L, R)
            check_lemma4(base, L, R, values[gate[1]], values[gate[2]],
                         prefs, out, label)
            val = values[gate[1]] or values[gate[2]]
        outputs.append(out)
        values.append(val)
        fanout(node)


def main():
    # random Lemma 2 checks on arbitrary (non-compiled) markets
    rng = random.Random(1234)
    for t in range(1500):
        n = rng.randint(1, 9)
        M = tuple(tuple(rng.sample(range(n), n)) for _ in range(n))
        out = rng.randrange(n)
        Mp = add_relay(M, out)[0]
        check_lemma2(M, out, Mp)
    print("lemma2 random-market checks done", dict(RESULTS), flush=True)

    # exhaustive small circuits
    def gate_choices(k):
        return [("not", u) for u in range(k)] + [
            ("or", u, v) for u in range(k) for v in range(k)
        ]

    for s in (1, 2):
        for bits in itertools.product((False, True), repeat=s):
            frontier = [()]
            topos = [()]
            for gi in range(3):
                frontier = [p + (g,) for p in frontier for g in gate_choices(s + gi)]
                topos.extend(frontier)
            for topo in topos:
                replay(bits, topo, f"exh-s{s}", check_relays=False)
    print("exhaustive circuits done", flush=True)

    # targeted: case B with p2 >> p1  (left input true & shallow, right input false & DEEP)
    for depth in (2, 4, 8, 14):
        gates = [("or", 1, 1)]                       # node 2, False (src1=False)
        for i in range(depth - 1):
            gates.append(("or", 2 + i, 2 + i))       # deepen the false chain
        deep_false = 2 + depth - 1
        gates.append(("or", 0, deep_false))          # CASE B: x1=1 early, x2=0 late
        replay((True, False), gates, f"caseB-deep-d{depth}", check_relays=True)
    print("case-B targeted done", flush=True)

    # targeted: case C with deep-false left
    for depth in (2, 4, 8, 14):
        gates = [("or", 1, 1)]
        for i in range(depth - 1):
            gates.append(("or", 2 + i, 2 + i))
        deep_false = 2 + depth - 1
        gates.append(("or", deep_false, 0))          # CASE C: x1=0 late, x2=1 early
        replay((True, False), gates, f"caseC-deep-d{depth}", check_relays=True)

    # targeted: case D cascades (deferral stacking)
    for depth in (4, 8, 16):
        gates = [("or", i, i) for i in range(depth)]
        replay((False,), gates, f"caseD-cascade-d{depth}", check_relays=True)
    # case D with staggered blocks: two independent false chains of different depth
    for d1, d2 in ((1, 6), (6, 1), (3, 9)):
        gates = []
        a = 0
        for _ in range(d1):
            gates.append(("or", a, a))
            a = 2 + len(gates) - 1
        b = 1
        for _ in range(d2):
            gates.append(("or", b, b))
            b = 2 + len(gates) - 1
        gates.append(("or", a, b))
        replay((False, False), gates, f"caseD-stagger-{d1}-{d2}", check_relays=True)
    print("case-C/D targeted done", flush=True)

    # random fuzz over the certificate machinery
    rng = random.Random(777)
    for t in range(500):
        s = rng.randint(1, 4)
        ng = rng.randint(1, 10)
        bits = [bool(rng.getrandbits(1)) for _ in range(s)]
        gates = []
        for gi in range(ng):
            k = s + gi
            if rng.random() < 0.3:
                gates.append(("not", rng.randrange(k)))
            else:
                gates.append(("or", rng.randrange(k), rng.randrange(k)))
        replay(bits, gates, f"fuzz-{t}", check_relays=(t % 5 == 0))
    print("fuzz done", flush=True)

    print("\n==== RESULTS ====")
    for k in sorted(RESULTS):
        print(f"  {k}: {RESULTS[k]}")
    print(f"\nVIOLATIONS recorded: {len(VIOLATIONS)}")
    for v in VIOLATIONS[:15]:
        print("  ", v)
    if not VIOLATIONS:
        print("All proof-text certificates verified; NO Condition D violation found.")


if __name__ == "__main__":
    main()
