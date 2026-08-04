"""Is Lemma 4 TRUE for an ARBITRARY market containing two rail-shaped
substructures, without invariant E?  Build a market that is exactly a compiled
market PLUS one extra agent who strictly envies a load house, then apply the
OR extension and compare TTC against Lemma 4's claimed sigma+.

If the claim fails, Condition D cannot be discharged for arbitrary M
("as stated"); it needs the compiled-market invariant E as a hypothesis.
"""
import sys
sys.path.insert(0, "/tmp/hmph-repro")
from ttc import ttc
from fanout import _source, _disjoint_union, add_relay, connect_or_rails, \
    expected_or_allocation

# compiled core: one source bit 0, two rails on it (both x = 0)
prefs, outs = _disjoint_union([_source(False)])
prefs, rail1 = add_relay(prefs, outs[0])
prefs, rail2 = add_relay(prefs, outs[0])
n = len(prefs)
r1, l1 = rail1
r2, l2 = rail2
sigma = ttc(prefs)
print("compiled market n =", n, "rails:", rail1, rail2, "sigma:", sigma)

# adversarial extra agent e: ranks load house l2 FIRST -> strictly envies it
# unless it receives l2 itself (it will not: l2 top-chooses r2's side).
e = n
rows = [tuple(row) + (e,) for row in prefs]          # e's house at the bottom
rows.append((l2, e) + tuple(h for h in range(n) if h != l2))
sigma_e = ttc(rows)
envies = sigma_e[e] != l2 and True
print("extended market sigma:", sigma_e,
      "| agent e receives", sigma_e[e], "| strictly envies l2:",
      sigma_e[e] != l2)

# x-values: both rails produced by the bit-0 source => x1 = x2 = 0 in the
# compiled market; recompute beta on the extended market to be honest.
x1 = sigma_e[l1] != l1
x2 = sigma_e[l2] != l2
print("x1 =", x1, "x2 =", x2, "(Lemma 4 case)", (x1, x2))

prefs_plus, gate = connect_or_rails(rows, rail1, rail2)
claimed = expected_or_allocation(sigma_e, rail1, rail2, x1, x2)
actual = ttc(prefs_plus)
print("claimed sigma+ :", tuple(claimed))
print("actual  sigma+ :", tuple(actual))
print("LEMMA 4 HOLDS FOR THIS M:", tuple(claimed) == tuple(actual))
if tuple(claimed) != tuple(actual):
    print("beta+(g) claimed:", claimed[gate] == gate,
          "actual:", actual[gate] == gate)
