"""Search for a counterexample to Lemma 4 AS STATED (arbitrary M).

The O-extension and Lemma 4's statement use only: rows of ell_1 and ell_2
begin (r_1, ell_1, ...) and (r_2, ell_2, ...).  Everything else about M is
unconstrained by the statement.  Sample random markets with that prefix
property, apply connect_or_rails, and compare TTC(M+) to the claimed sigma+.
"""
import random
import sys
sys.path.insert(0, "/tmp/hmph-repro")
from ttc import ttc
from fanout import connect_or_rails, expected_or_allocation

rng = random.Random(7)
fails = {"00": 0, "01": 0, "10": 0, "11": 0}
tried = {"00": 0, "01": 0, "10": 0, "11": 0}
first_fail = {}

for trial in range(60000):
    n = rng.randint(6, 9)
    # designate two disjoint rails among the first four indices
    r1, l1, r2, l2 = 0, 1, 2, 3
    rows = []
    for i in range(n):
        rest = list(range(n))
        rng.shuffle(rest)
        if i == l1:
            rest = [h for h in rest if h not in (r1, l1)]
            rows.append((r1, l1, *rest))
        elif i == l2:
            rest = [h for h in rest if h not in (r2, l2)]
            rows.append((r2, l2, *rest))
        else:
            rows.append(tuple(rest))
    prefs = tuple(rows)
    sigma = ttc(prefs)
    x1 = sigma[l1] != l1
    x2 = sigma[l2] != l2
    key = f"{int(x1)}{int(x2)}"
    tried[key] += 1
    prefs_plus, gate = connect_or_rails(prefs, (r1, l1), (r2, l2))
    claimed = expected_or_allocation(sigma, (r1, l1), (r2, l2), x1, x2)
    actual = ttc(prefs_plus)
    if tuple(actual) != tuple(claimed):
        fails[key] += 1
        if key not in first_fail:
            first_fail[key] = (prefs, sigma, tuple(claimed), tuple(actual))

print("tried:", tried)
print("fails:", fails)
for key, (prefs, sigma, claimed, actual) in sorted(first_fail.items()):
    print(f"\n-- first failing instance, case {key} --")
    print("prefs =", prefs)
    print("sigma =", tuple(sigma))
    print("claimed sigma+ =", claimed)
    print("actual  sigma+ =", actual)
    g = len(prefs)
    print("beta+(g): claimed", claimed[g] == g, "actual", actual[g] == g)
