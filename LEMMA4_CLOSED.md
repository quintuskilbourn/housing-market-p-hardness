# Closing Condition D: an ordering-free proof of Lemma 4

**Status.** This closes the gap declared in `PROOF.md` ("Lemma 4 (the OR combiner) is
proved modulo one explicitly stated side condition, Condition D"). The route is the one
sketched as §7 option 2 in spirit — avoid deferral entirely — but implemented via an
ordering-free characterisation of the strict core rather than certificate splicing.
Certificates, block orderings, and deferrals do not appear at all.

Two changes to the paper's structure are required and are **not optional**:

1. Lemma 4 must be **restated**: it is *false* for an arbitrary market containing two
   rail-prefixed loads (counterexamples below, ~17% failure rate on random such markets;
   in case (1,0) the gate even computes the wrong bit). The correct statement carries a
   compiled-market invariant **E** as a hypothesis.
2. A new **Lemma E** (invariant preservation) is added, proved by induction over
   `COMPILE`. Theorem 2's induction then supplies E at every OR application, so the
   reduction and Theorems 2–5 are unchanged.

---

## 1. The characterisation

Let `M = (n, ≻)` be a housing market with strict preferences and `σ` an allocation.
Define the **weak-improvement digraph** `D_M(σ)` on vertex set `[n]`:

```
i → j   iff   j ⪰_i σ(i)        (edge is STRICT iff j ≻_i σ(i)).
```

Since preferences are strict, the unique non-strict out-edge of `i` is `i → σ(i)`.

> **Lemma C (cycle characterisation of weak blocking).** `σ` is weakly blocked in `M`
> iff `D_M(σ)` contains a cycle with at least one strict edge.

*Proof.* (⇐) Let the closed walk `W` contain the strict edge `(u, v)`. If `u = v` then
`v = u ≻_u σ(u)`, and the singleton coalition `{u}` with `τ = id` weakly blocks (its
member is strictly better off with its own endowment). Otherwise extract from `W` a
simple path `P : v ⇝ u`; then `P + (u → v)` is a simple cycle `i_1 → ⋯ → i_k → i_1`
containing `(u, v)`. Take `C := {i_1, …, i_k}` and `τ(i_j) := i_{j+1 (mod k)}`: `τ` is a
permutation of `C` with `τ(C) = C`; every cycle edge gives `τ(i) ⪰_i σ(i)`; the edge
`(u, v)` gives strict preference for `u`. So `C` weakly blocks `σ`.
(⇒) Let `C` weakly block via `τ`. Decompose the permutation `τ` into disjoint cycles;
some cycle `K` contains an agent that is strictly better off. For every `i ∈ K`,
`τ(i) ⪰_i σ(i)` is an edge of `D_M(σ)`, so `K` is a cycle of `D_M(σ)` with at least one
strict edge. ∎

> **Theorem C′ (ordering-free characterisation of the TTC allocation).**
> `σ = σ_M` iff `D_M(σ)` has no cycle containing a strict edge.

*Proof.* By Fact 1 (Roth–Postlewaite 1977) the set of allocations that are not weakly
blocked — the strict core — is exactly `{σ_M}`. Combine with Lemma C. ∎

*Remarks.* Lemma C is the standard cycle-decomposition argument (the weak-core /
strict-blocking analogue is already proved in Lean in this project,
`Simkin/WeakCoreCycle.lean`, quoted in `ttc.py:3-7`; the strict-core version differs
only in the labelling of the equality edges). Independently re-verified here:
exhaustive `n = 3` (all 216 markets × all 6 allocations, triple-checked against a
brute-force all-coalitions/all-permutations blocking oracle and against TTC) plus
43,920 random `(market, allocation)` pairs at `n = 4..6` — 0 disagreements
(`verify_condition_d_closure.py`, PART1).

**Why this closes the gap in principle:** to prove `σ_{M⁺} = σ⁺` one no longer needs to
exhibit a valid round certificate (the deferral technique that generated Condition D).
It suffices to show the *claimed* `σ⁺` is a permutation admitting no strict-edge cycle —
a purely local, ordering-free condition.

---

## 2. The compiled-market invariant

Call a load house `ℓ` **unconsumed** if its rail is still in some queue `Q_v` of
`COMPILE` (it has been produced by `R` and not yet popped).

> **Invariant E.** In the current compiled market `M` with `σ := σ_M`:
> for every unconsumed rail `(r, ℓ)`, **no agent strictly prefers house `ℓ` to its own
> assignment**: `{ i : ℓ ≻_i σ(i) } = ∅`.
>
> **Invariant H (holder).** The holder of an unconsumed load house `ℓ` produced for
> node `v` is `σ^{-1}(ℓ) = ℓ` if `val(v) = 0`, and `= r` if `val(v) = 1`.

E is deliberately weaker than the two refuted candidate invariants of `PROOF.md`
(§3, Lemma 4): consumed loads *are* envied — every combiner `g` with `σ(g) = g`
strictly envies its consumed `ℓ_1` (its top choice), and in case (0,1) the consumed
`ℓ_1` strictly envies the consumed `ℓ_2`. That is exactly the measured phenomenon
("combiner agents also envy load houses") that killed the stronger candidates. E
quantifies only over **unconsumed** loads, and there it is exact.

> **Lemma E (preservation).** E and H hold after every step of `COMPILE`.

*Proof.* Induction over the steps. **Base:** after the source union there are no rails.

**Step `R(M, out)`** (Lemma 2 supplies `σ⁺`). *New rail `(r, ℓ)`:* house `ℓ` is
bottom-ranked in `≻⁺_i` for every `i ∈ [n]` (§2.3), and `σ⁺(i) ∈ [n] ∪ {r}` is ranked
above it, so no old agent strictly envies `ℓ`; agent `r` has `≻⁺_r = (out, ℓ, r, …)`
with `σ⁺(r) ∈ {out, ℓ}` — `out` is above `ℓ` and `ℓ` is equality, never strict; agent
`ℓ` has `σ⁺(ℓ) ∈ {r, ℓ}`, both ranked ≥ `ℓ`'s own house. H for the new rail is Lemma 2's
case split. *Old unconsumed rails `ℓ°`:* for every `i` with `σ⁺(i) = σ(i)` the set of
old houses above the assignment is unchanged (insertions do not reorder old houses), so
no new envy by the inductive hypothesis. The only agent whose assignment changes is `c`
(case `c ≠ out`, `out ↦ r`); since `r` sits immediately above `out` in `≻⁺_c`, the set
of houses strictly above `σ⁺(c) = r` equals the set strictly above `out = σ(c)` —
unchanged, so no new envy. The new agents rank every old load in their increasing tails,
strictly below their assignments. H: the only house whose holder changes is `out`
(`c ↦ r`), and `out` is never an unconsumed load (rails are popped before use as `out`).

**Step `O(M, (r_1,ℓ_1), (r_2,ℓ_2))`** (Lemma 4's `σ⁺`, proved below — the two proofs
interleave along the compile order, so at each step the needed instance is available).
The consumed rails leave E's scope. For `i ∉ {ℓ_1, ℓ_2, g}` neither row (on old houses)
nor assignment changes. The strict-envy sets of the three modified agents, read off the
edited rows and `σ⁺` per case, are: `ℓ_1`: `∅` (A,B), `{r_1, ℓ_2}` (C), `{r_1}` (D);
`ℓ_2`: `∅` (A,C), `{r_2, g}` (B), `{r_2}` (D); `g`: `{ℓ_1}` (A,B,C), `∅` (D). None
contains an unconsumed load (`r_1, r_2` are relays, `g` a combiner, `ℓ_1, ℓ_2` just
consumed). H: only houses `ℓ_1, ℓ_2, g` change holders. **NOT steps** change nothing. ∎

*(Machine-checked: E and H re-verified from scratch after every one of 36,788 relay
steps and every gate application over 6,800 compiled markets, 129,501 checks, 0
failures.)*

---

## 3. Lemma 4, restated and proved

> **Lemma 4′ (OR combiner, closed).** Let `M` be a compiled market satisfying E and H
> whose allocation is `σ = σ_M`, with two distinct unconsumed rails, and let
> `M⁺ := O(M, (r_1,ℓ_1), (r_2,ℓ_2))`, `x_k := ¬β_M(ℓ_k)`. Then `σ_{M⁺} = σ⁺` exactly as
> in Lemma 4, and in particular `β_{M⁺}(g) = x_1 ∨ x_2` and `β_{M⁺}(a) = β_M(a)` for
> all `a ∉ {ℓ_1, ℓ_2}`.

*Proof.* In each case `σ⁺` is a permutation of `[n+1]`; by Theorem C′ it suffices to
show `D_{M⁺}(σ⁺)` has no strict-edge cycle. Write `D := D_M(σ)` and `D⁺ := D_{M⁺}(σ⁺)`.
`D` has no strict-edge cycle (Theorem C′ applied to `σ = σ_M`).

**Frame facts.** Only the rows of `ℓ_1, ℓ_2` change and `g` is appended (§2.4); every
other row is `≻_i` with `g` at the bottom, and `σ⁺(i) = σ(i)` off `{ℓ_1, ℓ_2, g}`.
Hence for `i ∉ {ℓ_1, ℓ_2, g}`: the out-edges of `i` in `D⁺`, with their strictness,
are identical to those in `D`, and `i` has no edge to `g` (house `g` is bottom-ranked,
`σ⁺(i) ∈ [n]`). By E and H, the in-edges of an unconsumed — in `M` — load house `ℓ_k`
from agents outside `{ℓ_1, ℓ_2, g}` are: none if `x_k = 0` (holder is `ℓ_k` itself);
exactly the equality edge `r_k → ℓ_k` if `x_k = 1` (holder `r_k`). The edited rows give
the modified agents' out-edges directly (strict marked `s`, equality `w`):

| case (x₁,x₂) | out(ℓ₁) | out(ℓ₂) | out(g) | in(g) |
|---|---|---|---|---|
| A (1,1) | r₁ ʷ | r₂ ʷ | ℓ₁ ˢ, g ʷ | g |
| B (1,0) | r₁ ʷ | r₂ ˢ, g ˢ, ℓ₂ ʷ | ℓ₁ ˢ, g ʷ | ℓ₂, g |
| C (0,1) | r₁ ˢ, ℓ₂ ˢ, ℓ₁ ʷ | r₂ ʷ | ℓ₁ ˢ, g ʷ | g |
| D (0,0) | r₁ ˢ, ℓ₂ ʷ | r₂ ˢ, g ʷ | ℓ₁ ʷ | ℓ₂ |

Suppose `Z` is a simple cycle in `D⁺` with a strict edge (by Lemma C's extraction step,
if any strict-edge closed walk exists a simple one does, or a strict self-loop — no
agent has a strict self-loop under any `σ⁺` above, since each `σ⁺(i)` is weakly above
house `i` in `≻⁺_i` by inspection... it is not needed: the reachability argument below
covers self-loops as `u = v`).

**Case A (1,1).** `in(g) = {g}`: no simple cycle passes `g`. A cycle avoiding `g` uses
only out-edges of agents in `[n]`, which coincide with `D`'s (for `ℓ_1, ℓ_2` too:
`{r_1 ʷ}`, `{r_2 ʷ}` in both). So `Z ⊆ D`: contradiction. *(No invariant needed —
matching the search result below that case (1,1) never fails even on arbitrary M.)*

**Case B (1,0).** In `D⁺` the in-edges of `ℓ_2` are `{ℓ_2}` only (holder `ℓ_2`, E for
`ℓ_2`; `ℓ_1` points `r_1 ʷ` only; `g`'s edges are `ℓ_1, g`). So no simple cycle passes
`ℓ_2`. Hence no cycle uses `ℓ_2 → g` or `ℓ_2 → r_2`; since `in(g) ⊆ {ℓ_2, g}`, no cycle
passes `g` either. A strict cycle avoiding `{ℓ_2, g}` has all out-edges as in `D`
(`ℓ_1`: `{r_1 ʷ}` in both): contradiction.

**Case C (0,1).** `in(g) = {g}`: no cycle passes `g`. In-edges of `ℓ_1` are `{ℓ_1, g}`
(holder `ℓ_1`, E; the only modified candidate is `g`): with `g` excluded, no simple
cycle passes `ℓ_1`. In-edges of `ℓ_2` are `{ℓ_1, r_2}`; with `ℓ_1` excluded a cycle
through `ℓ_2` enters from `r_2` and must exit `ℓ_2 → r_2` (its only out-edge) — the
2-cycle `r_2 ⇄ ℓ_2`, both equality edges (σ⁺ swaps them), no strict edge; a longer
simple cycle would visit `r_2` twice. So a strict cycle avoids `{g, ℓ_1, ℓ_2}` and lies
in `D`: contradiction.

**Case D (0,0).** In-edges: `in(ℓ_1) = {g}` (E + holder `ℓ_1`; `ℓ_2` and `ℓ_1` do not
point at `ℓ_1`), `in(ℓ_2) = {ℓ_1}`, `in(g) = {ℓ_2}`. So any simple cycle meeting
`{ℓ_1, ℓ_2, g}` contains the arcs `g → ℓ_1`, `ℓ_1 → ℓ_2`, `ℓ_2 → g` — i.e. it *is* the
triangle `ℓ_1 → ℓ_2 → g → ℓ_1`, whose edges are all equality edges of `σ⁺` (it is
precisely the trade `σ⁺` executes): no strict edge. In particular the strict edges
`ℓ_1 → r_1` and `ℓ_2 → r_2` lie on no cycle: a simple cycle through `ℓ_1 → r_1` must
re-enter `ℓ_1` via `g`, `g` via `ℓ_2`, `ℓ_2` via `ℓ_1` — revisiting `ℓ_1`. A strict
cycle avoiding all three lies in `D`: contradiction.

In every case `D⁺` has no strict-edge cycle, so `σ⁺` is unblocked in `M⁺`, and by
Theorem C′, `σ_{M⁺} = σ⁺`. ∎

**Patch to the paper.** Replace Lemma 4 by Lemma 4′ (hypotheses E, H), insert Lemma C /
Theorem C′ in §1 and Lemma E in §3, and in Theorem 2's induction add "E and H hold" to
the invariant (base: vacuous; steps: Lemma E). Nothing else changes; Condition D and §7
route 1 are deleted.

---

## 4. Lemma 4 as originally stated is FALSE for arbitrary M

The original statement quantifies over any `M` "containing two distinct unconsumed
rails". Under the weakest reading (the rows of `ℓ_1, ℓ_2` begin `(r_1, ℓ_1, …)`,
`(r_2, ℓ_2, …)` — the only facts §2.4 and (F1) use about `M`), the lemma is false:
random markets with exactly that prefix property violate the conclusion in ≈17% of
draws (`search_arbitrary_M.py`, 60,000 draws: case (0,0) 5,084/15,207 fail, (0,1)
2,410/15,011, (1,0) 2,548/14,993, **(1,1) 0/14,789**). In a failing (1,0) instance the
combiner bit is wrong: claimed `β⁺(g) = 1`, actual `0` — i.e. on such markets the OR
gadget *miscomputes*. The zero failure rate in case (1,1) matches the proof: Case A is
the one case needing no invariant. So the side condition cannot be discharged "as
stated"; it is a genuine property of *compiled* markets, which is exactly what
Invariant E captures.

---

## 5. Machine verification

`verify_condition_d_closure.py` (this directory; imports the reduction's own
`ttc.py` / `gadgets.py` / `fanout.py` from the repo under review):

- **PART1 (Theorem C′):** exhaustive `n = 3` — all 216 markets × 6 allocations, with a
  brute-force all-coalition weak-blocking oracle: `blocked ⟺ strict-edge-cycle ⟺
  σ ≠ TTC`, 1,296 + 43,920 random pairs (`n = 4..6`), 0 disagreements.
- **PART2 (Lemmas E and 4′ on real compiled markets):** 6,800 compiled markets
  (exhaustive circuits ≤ 2 sources × ≤ 3 or/not gates; 400 random DAGs ≤ 5 sources,
  ≤ 12 gates with genuine fan-out; reconvergent chains to depth 32; largest market 226
  agents). After **every** relay and gate step: E and H re-checked from scratch
  (129,501 checks). At **every** OR step (15,153 total; cases A/B/C/D = 5,730 / 2,343 /
  2,209 / 4,871): the claimed `σ⁺` verified unblocked via the characterisation, then
  cross-checked equal to a fresh TTC run; the full in/out-edge tables above verified
  exactly; the `D⁺ = D` restriction off `{ℓ_1, ℓ_2, g}` verified edge-by-edge with
  strictness. 0 failures.

All runs: exit 0, output logged in this directory.
