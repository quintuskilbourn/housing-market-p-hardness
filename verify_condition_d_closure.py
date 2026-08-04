"""Independent verification for closing Condition D in PROOF.md Lemma 4.

Route: the ordering-free (blocking-cycle) characterisation of the strict core.

  CHAR:  sigma = sigma_M  <=>  the weak-improvement digraph D(sigma) has no cycle
         containing at least one strict edge, where
             i -> j   iff  house j >=_i sigma(i)   (strict iff  j >_i sigma(i)).

Part 1 re-verifies CHAR from scratch against (a) a brute-force weak-blocking
oracle over all coalitions and all permutations of each coalition, and (b) TTC.

Part 2 checks the structural claims that make the ordering-free proof of
Lemma 4 go through on REAL COMPILED MARKETS, at every compile step:

  E  (key invariant): no agent strictly prefers an UNCONSUMED load house to its
     own assignment.  (Consumed loads may be envied -- that is the measured
     phenomenon that refuted the two candidate invariants in PROOF.md.)
  H  (holder): house ell of an unconsumed rail (r, ell) produced by node v is
     held by r if val(v)=1, by ell if val(v)=0.
  OR (per OR gate, the four cases x1,x2 in {0,1}^2): in D+(sigma+) on M+:
     - the in/out edge sets of ell_1, ell_2, g are exactly the claimed tables;
     - the restriction of D+ to agents outside {ell_1, ell_2, g} is identical
       (edges and strictness) to D(sigma) on M;
     - no agent outside {ell_1, ell_2, g} has an edge to g;
     - the claimed sigma+ has NO strict-edge cycle in M+ (hence by CHAR it IS
       sigma_{M+}), cross-checked against an actual TTC run.
"""
from __future__ import annotations

import itertools
import random
import re
import subprocess
import sys
from collections import Counter, deque
from pathlib import Path

sys.path.insert(0, "/tmp/hmph-repro")

from ttc import rank_matrix, ttc, random_market  # noqa: E402
from gadgets import expected_allocation  # noqa: E402
from fanout import (  # noqa: E402
    _disjoint_union,
    _source,
    add_relay,
    connect_or_rails,
    expected_or_allocation,
)


# ----------------------------------------------------------------- digraph ---

def edge_sets(prefs, sigma):
    """Return (strict, weak) where strict[i]/weak[i] are sets of targets.

    weak[i] is the single equality target {sigma[i]}; the digraph edge set is
    strict[i] | weak[i]."""
    rank = rank_matrix(prefs)
    n = len(prefs)
    strict = [set() for _ in range(n)]
    weak = [set() for _ in range(n)]
    for i in range(n):
        cur = rank[i][sigma[i]]
        for j in range(n):
            if rank[i][j] < cur:
                strict[i].add(j)
        weak[i].add(sigma[i])
    return strict, weak


def has_strict_edge_cycle(prefs, sigma):
    """Closed walk containing >=1 strict edge  <=>  exists strict edge (u,v)
    with u reachable from v."""
    strict, weak = edge_sets(prefs, sigma)
    n = len(prefs)
    adj = [sorted(strict[i] | weak[i]) for i in range(n)]

    def reachable(src):
        seen = {src}
        stack = [src]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return seen

    for u in range(n):
        if not strict[u]:
            continue
        for v in strict[u]:
            if u in reachable(v):
                return True
    return False


def brute_force_weakly_blocked(prefs, sigma):
    """Direct definition: some coalition C and permutation tau of C with
    tau(i) >=_i sigma(i) for all i in C, strict for at least one."""
    n = len(prefs)
    rank = rank_matrix(prefs)
    for size in range(1, n + 1):
        for C in itertools.combinations(range(n), size):
            for tau in itertools.permutations(C):
                any_strict = False
                ok = True
                for a, t in zip(C, tau):
                    if rank[a][t] < rank[a][sigma[a]]:
                        any_strict = True
                    elif t != sigma[a]:
                        ok = False
                        break
                if ok and any_strict:
                    return True
    return False


# ------------------------------------------------- Part 1: characterisation ---

def part1():
    checked = 0
    # exhaustive n = 3: every market x every allocation, triple-checked
    perms3 = list(itertools.permutations(range(3)))
    for prefs in itertools.product(perms3, repeat=3):
        t = ttc(prefs)
        for sigma in perms3:
            blocked = brute_force_weakly_blocked(prefs, sigma)
            cyc = has_strict_edge_cycle(prefs, sigma)
            assert blocked == cyc, (prefs, sigma)
            assert (not cyc) == (sigma == t), (prefs, sigma, t)
            checked += 1
    print(f"PART1 exhaustive n=3: {checked} (market, allocation) pairs, "
          f"brute-blocking == strict-cycle == (sigma==TTC)")

    rng = random.Random(20260804)
    extra = 0
    for n in (4, 5, 6):
        for _ in range(300):
            prefs = random_market(n, rng)
            t = ttc(prefs)
            for sigma in itertools.permutations(range(n)):
                blocked = brute_force_weakly_blocked(prefs, sigma)
                cyc = has_strict_edge_cycle(prefs, sigma)
                assert blocked == cyc, (prefs, sigma)
                assert (not cyc) == (tuple(sigma) == tuple(t)), (prefs, sigma)
                extra += 1
            if n == 6:
                break  # 720 perms x 300 markets too slow; one market per loop
    print(f"PART1 random n=4..6: {extra} additional (market, allocation) pairs, "
          f"0 disagreements")


# ------------------------------------- Part 2: compiled-market invariants ---

class Violation(AssertionError):
    pass


def strict_enviers(prefs, sigma, house):
    rank = rank_matrix(prefs)
    return [i for i in range(len(prefs))
            if rank[i][house] < rank[i][sigma[i]]]


def check_E_and_H(prefs, sigma, unconsumed, values, counts):
    """E: no strict envy of any unconsumed load. H: its holder is r or ell."""
    holder_of = {h: i for i, h in enumerate(sigma)}
    for (r, ell, node) in unconsumed:
        env = strict_enviers(prefs, sigma, ell)
        if env:
            raise Violation(f"E FAILS: load {ell} strictly envied by {env}")
        want_holder = r if values[node] else ell
        if holder_of[ell] != want_holder:
            raise Violation(
                f"H FAILS: load {ell} held by {holder_of[ell]}, "
                f"expected {want_holder}")
        counts["E_checks"] += 1


def or_case_tables(l1, l2, g, r1, r2, x1, x2):
    """Claimed out/in edge sets of the three modified agents in D+(sigma+)."""
    if x1 and x2:      # A
        out = {l1: (set(), {r1}), l2: (set(), {r2}), g: ({l1}, {g})}
        inn = {l1: {r1, g}, l2: {r2}, g: {g}}
    elif x1:           # B
        out = {l1: (set(), {r1}), l2: ({r2, g}, {l2}), g: ({l1}, {g})}
        inn = {l1: {r1, g}, l2: {l2}, g: {l2, g}}
    elif x2:           # C
        out = {l1: ({r1, l2}, {l1}), l2: (set(), {r2}), g: ({l1}, {g})}
        inn = {l1: {l1, g}, l2: {l1, r2}, g: {g}}
    else:              # D
        out = {l1: ({r1}, {l2}), l2: ({r2}, {g}), g: (set(), {l1})}
        inn = {l1: {g}, l2: {l1}, g: {l2}}
    return out, inn


def check_or_step(prefs0, sigma0, prefs1, claimed_sigma1,
                  left, right, x1, x2, counts):
    r1, l1 = left
    r2, l2 = right
    g = len(prefs1) - 1
    mods = {l1, l2, g}

    # (1) the decisive step of the ordering-free proof:
    #     the CLAIMED sigma+ is unblocked in M+  (=> equals TTC by CHAR)
    if has_strict_edge_cycle(prefs1, claimed_sigma1):
        raise Violation("claimed sigma+ IS weakly blocked in M+")
    actual = ttc(prefs1)
    if tuple(actual) != tuple(claimed_sigma1):
        raise Violation("CHAR route disagrees with TTC ground truth")

    # (2) edge tables for the modified agents
    strict1, weak1 = edge_sets(prefs1, claimed_sigma1)
    out_tab, in_tab = or_case_tables(l1, l2, g, r1, r2, x1, x2)
    for a, (st, wk) in out_tab.items():
        if strict1[a] != st or weak1[a] != wk:
            raise Violation(
                f"out-edge table mismatch agent {a} case ({x1},{x2}): "
                f"strict {strict1[a]} vs {st}, weak {weak1[a]} vs {wk}")
    n1 = len(prefs1)
    for target, expected_preds in in_tab.items():
        preds = {i for i in range(n1)
                 if target in (strict1[i] | weak1[i])}
        if preds != expected_preds:
            raise Violation(
                f"in-edge table mismatch house {target} case ({x1},{x2}): "
                f"{preds} vs {expected_preds}")

    # (3) restriction to unmodified agents identical to D(sigma) on M
    strict0, weak0 = edge_sets(prefs0, sigma0)
    for i in range(len(prefs0)):
        if i in mods:
            continue
        if strict1[i] != strict0[i] or weak1[i] != weak0[i]:
            raise Violation(f"unmodified agent {i} changed edges")
        if g in (strict1[i] | weak1[i]):
            raise Violation(f"unmodified agent {i} has an edge to g")

    counts[f"case_{int(x1)}{int(x2)}"] += 1


def compile_with_checks(source_bits, gates, counts):
    """Mirror of reduction.compile_or_not_dag with invariant checks injected."""
    source_count = len(source_bits)
    node_count = source_count + len(gates)
    outdegree = [0] * node_count
    for gate_index, gate in enumerate(gates):
        node = source_count + gate_index
        inputs = gate[1:2] if gate[0] == "not" else gate[1:3]
        for p in inputs:
            assert 0 <= p < node
            outdegree[p] += 1

    prefs, source_outputs = _disjoint_union([_source(b) for b in source_bits])
    sigma = ttc(prefs)
    outputs = list(source_outputs)
    values = list(source_bits)
    available = [deque() for _ in range(node_count)]
    unconsumed = set()   # (relay, load, producing node)

    def allocate_fanout(node):
        nonlocal prefs, sigma
        for _ in range(outdegree[node]):
            prefs, rail = add_relay(prefs, outputs[node])
            sigma = expected_allocation(sigma, outputs[node])
            assert tuple(ttc(prefs)) == tuple(sigma)   # Lemma 2/3 contract
            available[node].append(rail)
            unconsumed.add((rail[0], rail[1], node))
            check_E_and_H(prefs, sigma, unconsumed, values, counts)
            counts["relay_steps"] += 1

    for node in range(source_count):
        allocate_fanout(node)

    for gate_index, gate in enumerate(gates):
        node = source_count + gate_index
        if gate[0] == "not":
            p = gate[1]
            relay, load = available[p].popleft()
            unconsumed.discard((relay, load, p))
            outputs.append(load)
            values.append(not values[p])
        else:
            u, w = gate[1], gate[2]
            left = available[u].popleft()
            right = available[w].popleft()
            unconsumed.discard((left[0], left[1], u))
            unconsumed.discard((right[0], right[1], w))
            x1, x2 = values[u], values[w]
            prefs0, sigma0 = prefs, sigma
            prefs, gout = connect_or_rails(prefs0, left, right)
            sigma = expected_or_allocation(sigma0, left, right, x1, x2)
            check_or_step(prefs0, sigma0, prefs, sigma,
                          left, right, x1, x2, counts)
            outputs.append(gout)
            values.append(x1 or x2)
        check_E_and_H(prefs, sigma, unconsumed, values, counts)
        allocate_fanout(node)
    counts["markets"] += 1
    counts["largest"] = max(counts["largest"], len(prefs))


def part2():
    counts = Counter()

    # exhaustive small circuits: 1..2 sources, up to 3 gates
    for source_count in (1, 2):
        choices_at = lambda k: ([("not", v) for v in range(k)]
                                + [("or", a, b)
                                   for a in range(k) for b in range(k)])
        topologies = [()]
        frontier = [()]
        for gi in range(3):
            frontier = [pre + (gate,)
                        for pre in frontier
                        for gate in choices_at(source_count + gi)]
            topologies.extend(frontier)
            if len(topologies) > 4000:
                break
        for bits in itertools.product((False, True), repeat=source_count):
            for topo in topologies:
                compile_with_checks(bits, topo, counts)
    print(f"PART2 exhaustive: markets={counts['markets']}")

    # random DAGs with real fan-out
    rng = random.Random(4)
    for sample in range(400):
        source_count = rng.randint(1, 5)
        gate_count = rng.randint(1, 12)
        bits = [bool(rng.getrandbits(1)) for _ in range(source_count)]
        gates = []
        for gi in range(gate_count):
            k = source_count + gi
            if rng.getrandbits(1):
                gates.append(("not", rng.randrange(k)))
            else:
                gates.append(("or", rng.randrange(k), rng.randrange(k)))
        compile_with_checks(bits, gates, counts)

    # adversarial reconvergent chains (both bit values)
    for bit in (False, True):
        for depth in (8, 16, 32):
            gates = []
            out = 0
            for _ in range(depth):
                neg = 1 + len(gates)
                gates.append(("not", out))
                dis = 1 + len(gates)
                gates.append(("or", out, neg))
                out = dis
            compile_with_checks((bit,), gates, counts)

    print("PART2 totals:", dict(counts))
    for c in ("case_11", "case_10", "case_01", "case_00"):
        assert counts[c] > 0, f"OR case {c} never exercised"
    print("PART2 all four OR cases exercised; all invariant checks passed")


# ----------------------------------------- Part 3: write-up closure structure ---

def part3():
    proof = Path(__file__).with_name("PROOF.md").read_text()
    section1 = proof.split("## 2. The construction", 1)[0]
    section3 = proof.split("## 3. The gadget lemmas", 1)[1].split(
        "## 4. Correctness of the reduction", 1)[0]
    theorem2 = proof.split("> **Theorem 2 (Correctness).**", 1)[1].split(
        "> **Theorem 3 (Obliviousness).**", 1)[0]
    section7 = proof.split("## 7. Verification and remaining review", 1)[1].split(
        "## References", 1)[0]
    section1_compact = " ".join(section1.split())
    section3_compact = " ".join(section3.split())
    theorem2_compact = " ".join(theorem2.split())
    section7_compact = " ".join(section7.split())

    required_section1 = (
        "Lemma C (cycle characterisation of blocking)",
        "`D_M(σ)` contains a directed cycle with at least one strict edge",
        "decompose `τ` into disjoint cycles",
    )
    required_section3 = (
        "Invariant E (no envy of queued loads)",
        "Invariant H (holder)",
        "Lemma 4′ (OR combiner)",
        "Case A (`x_1=x_2=1`)",
        "Case B (`x_1=1,x_2=0`)",
        "Case C (`x_1=0,x_2=1`)",
        "Case D (`x_1=x_2=0`)",
        "Lemma E (preservation of E and H)",
        "**Relay `R(M,out)`.**",
        "**OR `O(M,(r_1,ℓ_1),(r_2,ℓ_2))`.**",
        "**NOT.**",
        "false in about 17%",
    )
    required_theorem2 = (
        "simultaneously",
        "E and H hold",
        "There is no circularity",
        "strictly earlier prefix",
    )
    required_section7 = (
        "There is no remaining Condition D assumption.",
        "ALL SIX VERIFICATION SCRIPTS PASSED",
    )
    forbidden_section3 = (
        "Condition D (deferral validity)",
        "B_1, …, B_{p_1}, {g}, {ℓ_2}",
        "proved modulo Condition D",
        "∎ (modulo Condition D)",
    )

    for marker in required_section1:
        assert marker in section1_compact, f"PROOF.md section 1 missing: {marker}"
    for marker in required_section3:
        assert marker in section3_compact, f"PROOF.md section 3 missing: {marker}"
    for marker in required_theorem2:
        assert marker in theorem2_compact, f"PROOF.md Theorem 2 missing: {marker}"
    for marker in required_section7:
        assert marker in section7_compact, f"PROOF.md section 7 missing: {marker}"
    for marker in forbidden_section3:
        assert marker not in section3_compact, f"PROOF.md retains obsolete text: {marker}"

    # Recompute the retained historical count from its canonical deterministic
    # generator; do not bless a stale prose literal merely because it is present.
    attack = Path(__file__).with_name("attack_certificates.py")
    run = subprocess.run(
        [sys.executable, str(attack)],
        cwd=attack.parent,
        check=True,
        capture_output=True,
        text=True,
    )
    live_fail_match = re.search(r"cert_case10_literal_FAIL: ([0-9]+)", run.stdout)
    live_checked_match = re.search(r"cert_case10_literal_checked: ([0-9]+)", run.stdout)
    assert live_fail_match and live_checked_match, (
        "attack_certificates.py did not report the Case-B literal-certificate counts"
    )
    live_counts = (int(live_fail_match.group(1)), int(live_checked_match.group(1)))
    prose_match = re.search(
        r"Case B certificate was invalid in ([0-9,]+) of ([0-9,]+) compiled Case-B instances",
        section3_compact,
    )
    assert prose_match, "PROOF.md erratum is missing the Case-B failure count"
    prose_counts = tuple(int(value.replace(",", "")) for value in prose_match.groups())
    assert prose_counts == live_counts, (
        f"PROOF.md Case-B count {prose_counts} != live attack_certificates.py count {live_counts}"
    )
    print("PART3 PROOF.md structure: Lemma C, Lemma 4′ cases A-D, Lemma E, simultaneous induction present")
    print(
        "PART3 obsolete Condition D proof and invalid Case B certificate absent; "
        f"erratum count matches live attack_certificates.py ({live_counts[0]}/{live_counts[1]})"
    )


if __name__ == "__main__":
    part1()
    part2()
    part3()
    print("ALL CHECKS PASSED")
