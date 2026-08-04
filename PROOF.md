# A logspace reduction from Circuit Value to OWN-HOUSE-TTC

This document gives the reduction in full formal detail, together with proofs.

**Status of each step, stated up front.** All lemmas and theorems below are proved without
Condition D. The former OR-combiner gap is closed by Lemma C, the compiled-market invariants E
and H, Lemma 4′, and the simultaneous induction in Theorem 2. The reduction has also survived
16,245 independently compiled adversarial markets and is verified by the reproducible checks in
§7 and `README.md`. Nothing here has been checked by a proof assistant.

---

## 1. Preliminaries

### 1.1 Housing markets

A **housing market** is a pair `M = (n, ≻)` where `≻ = (≻_0, …, ≻_{n−1})` and each `≻_i` is a
strict total order on the house set `H = {0, …, n−1}`. Agent `i` initially owns house `i`. An
**allocation** is a permutation `σ` of `[n]`; agent `i` receives house `σ(i)`.

A coalition `C ⊆ [n]` **blocks** `σ` if there is a permutation `τ` of `C` with `τ(C) = C` such
that `τ(i) ⪰_i σ(i)` for all `i ∈ C`, with strict preference for at least one. The **strict
core** is the set of unblocked allocations.

### 1.2 Top Trading Cycles

Maintain `R ⊆ [n]`, initially `[n]`. In each round every `i ∈ R` points at
`top_R(i) := max_{≻_i} R`. This is well defined: `i ∈ R`, so `R ≠ ∅`. The functional graph
`i ↦ top_R(i)` on the finite set `R` contains at least one cycle. Remove all cycles, setting
`σ(i) := top_R(i)` for every `i` on a removed cycle, and delete those agents from `R`. Repeat
until `R = ∅`.

> **Fact 1** (Shapley–Scarf 1974; Roth–Postlewaite 1977). TTC terminates; its output does not
> depend on which cycles are removed in which order; and under strict preferences the strict
> core of `M` is exactly `{σ_M}`, the singleton containing the TTC allocation.

We write `σ_M` for the TTC allocation and define the **retention bit**

```
β_M(a) := [ σ_M(a) = a ]      ("agent a keeps its own house").
```

### 1.3 An ordering-free strict-core characterisation

For a market `M` and allocation `σ`, define the **weak-improvement digraph** `D_M(σ)` on
vertex set `[n]` by

```
i → j   iff   j ⪰_i σ(i),
```

and mark the edge strict when `j ≻_i σ(i)`. Since preferences are strict, the unique
non-strict out-edge of `i` is `i → σ(i)`.

> **Lemma C (cycle characterisation of blocking).** An allocation `σ` is blocked in `M` if and
> only if `D_M(σ)` contains a directed cycle with at least one strict edge.

*Proof.* (⇐) Let a closed walk contain the strict edge `(u,v)`. If `u=v`, the singleton
coalition `{u}` blocks by assigning `u` its own endowment. Otherwise extract from the walk a
simple path from `v` to `u`; together with `(u,v)` it is a simple directed cycle
`i_1 → ⋯ → i_k → i_1` containing a strict edge. Let `C := {i_1,…,i_k}` and assign each
`i_j` the next house `i_{j+1}` cyclically. Every member is weakly better off and the tail of
the strict edge is strictly better off, so `C` blocks `σ`.

(⇒) If `C` blocks via a permutation `τ` of `C`, decompose `τ` into disjoint cycles. Some cycle
contains an agent who is strictly better off. Every arc `i → τ(i)` of that cycle is an edge of
`D_M(σ)`, and at least one is strict. ∎

By Lemma C and Fact 1, an allocation is `σ_M` if and only if its weak-improvement digraph has no
cycle containing a strict edge. This is the criterion used in Lemma 4′.

### 1.4 The round certificate

Several proofs below use the following restatement of "TTC produces `σ`". It converts a claim
about a *procedure* into a claim about the *existence of a structure*, which is what makes the
gadget lemmas composable.

> **Fact 2 (Round certificate).** Let `M` be a market and `σ` an allocation. Then `σ = σ_M` if
> and only if there is an ordered partition `[n] = B_1 ⊎ B_2 ⊎ ⋯ ⊎ B_t` such that, writing
> `R_s := B_s ∪ B_{s+1} ∪ ⋯ ∪ B_t`, for every `s` and every `i ∈ B_s`:
>
> 1. `σ(B_s) = B_s`, and
> 2. `σ(i) = max_{≻_i} R_s`.
>
> We call `(B_1, …, B_t)` a **certificate** for `σ`.

*Proof.* (⇒) The TTC rounds themselves satisfy 1 and 2 by construction.

(⇐) Given such a partition, induct on `s`, using Fact 1's invariance of the TTC outcome under the
order in which cycles are removed. Suppose TTC is run on the remaining set `R_s` (true for `s=1`,
where `R_1 = [n]`). By 2, every `i ∈ B_s` points at `σ(i)`, and by 1 the restriction `σ|_{B_s}` is
a permutation of `B_s`; hence `B_s` is a disjoint union of cycles of the pointing graph on `R_s`.
By Fact 1 we may choose to remove exactly these cycles first, which assigns `σ|_{B_s}` and leaves
`R_{s+1}`. Repeating gives `σ`.

**Note.** The naive form of this induction — "at the start of round `s` of TTC the remaining set
is `R_s`" — is *false* for a coarsened certificate, since actual TTC also removes cycles lying
inside later blocks in the same round. The argument must go through cycle-removal-order
invariance, as above, not through the round-by-round identification. (Corrected 2026-08-04.)

Note that a certificate need not be the canonical round partition — it may be any refinement or
coarsening satisfying 1 and 2. We exploit this freedom throughout.

### 1.5 The decision problem

> **OWN-HOUSE-TTC.** *Input:* a market `M` given as `n` explicit preference lists, and an agent
> `k`. *Question:* is `σ_M(k) = k`?

Since the strict core is `{σ_M}` (Fact 1), this is equivalently a question about the strict core.

### 1.6 Reductions and Circuit Value

A **logspace many-one reduction** from `A` to `B` is a function `f` computed by a deterministic
Turing machine with a read-only input tape, a write-only one-way output tape and `O(log|x|)`
worktape, such that `x ∈ A ⟺ f(x) ∈ B`.

> **CIRCUIT VALUE (CVP).** *Input:* a Boolean circuit `C` over the basis `{∨, ¬}` — a DAG with
> unbounded fan-out, gates listed in topological order — an assignment `b` to its inputs, and a
> designated gate `g*`. *Question:* does `g*` evaluate to `1`?

> **Fact 3** (Ladner 1975). CVP is P-complete under logspace many-one reductions. This holds
> over `{∨, ¬}`: the basis is functionally complete, and rewriting `∧` by de Morgan
> (`u ∧ v ↦ ¬(¬u ∨ ¬v)`) is a logspace transformation increasing size by a constant factor.

Throughout, `C` has nodes `0, …, N−1`; nodes `0, …, S−1` are inputs carrying bits `b_0,…,b_{S−1}`;
node `S+j` is gate `j`, either `("not", u)` or `("or", u, v)` with all predecessors `< S+j`. Let
`E` be the total fan-in (`1` per NOT, `2` per OR), `G_∨` the number of OR gates, and `d(v)` the
out-degree (fan-out) of node `v`.

---

## 2. The construction

The market is built incrementally. Adding an agent always gives it the next unused index.

### 2.1 Source gadget

For a bit `b`, `Src(b)` is the 2-agent market

```
b = 1 :   ≻_0 = (0, 1)      ≻_1 = (1, 0)
b = 0 :   ≻_0 = (1, 0)      ≻_1 = (0, 1)
```

with **designated output agent** `0`.

### 2.2 Disjoint union

Given markets `M_1, …, M_k` with sizes `n_1, …, n_k`, `⨆ M_i` places them at consecutive index
blocks; each agent ranks its own component's houses first, in its component order, then all
houses outside its component in increasing index order.

### 2.3 Relay extension `R(M, out)`

Given a market `M` on `[n]` and an agent `out ∈ [n]`, define `R(M, out)` on `[n+2]`, with
**relay** `r := n` and **load** `ℓ := n+1`:

| agent | preference order |
|---|---|
| `out` | `≻_out`, then `r`, then `ℓ` |
| `i ∈ [n]\{out}` | `≻_i` with `r` inserted **immediately above** `out`, and `ℓ` appended at the bottom |
| `r` | `out`, `ℓ`, `r`, then `[n]\{out}` in increasing order |
| `ℓ` | `r`, `ℓ`, then `0, 1, …, n−1` in increasing order |

The pair `(r, ℓ)` is called a **rail**.

### 2.4 OR extension `O(M, (r_1,ℓ_1), (r_2,ℓ_2))`

Given `M` on `[n]` and two distinct rails, define `O(…)` on `[n+1]` with **combiner** `g := n`:

| agent | preference order |
|---|---|
| `ℓ_1` | `≻_{ℓ_1}` with `ℓ_2` moved to sit **immediately below** `r_1`; then `g` at the bottom |
| `ℓ_2` | `≻_{ℓ_2}` with `g` inserted **immediately below** `r_2` |
| `i ∈ [n]\{ℓ_1,ℓ_2}` | `≻_i` with `g` appended at the bottom |
| `g` | `ℓ_1`, `g`, then `[n]\{ℓ_1}` in increasing order |

Because `≻_{ℓ_k}` begins `(r_k, ℓ_k, …)` (§2.3), the two edited rows begin

```
≻⁺_{ℓ_1} = ( r_1 , ℓ_2 , ℓ_1 , … )        ≻⁺_{ℓ_2} = ( r_2 , g , ℓ_2 , … ).
```

### 2.5 The compiler

```
COMPILE(C, b):
  M ← ⨆_{s<S} Src(b_s)                         # source s occupies agents 2s, 2s+1
  out(s) ← 2s                                  # for s < S
  for v = 0 … S−1:                             # fan-out rails for inputs
      repeat d(v) times: M ← R(M, out(v)); push the new rail onto queue Q_v
  for j = 0 … G−1, with v = S+j:
      if gate j = ("not", u):
          pop a rail (r, ℓ) from Q_u ;  out(v) ← ℓ            # no change to M
      if gate j = ("or", u, w):
          pop (r_1,ℓ_1) from Q_u ; pop (r_2,ℓ_2) from Q_w
          M ← O(M, (r_1,ℓ_1), (r_2,ℓ_2)) ;  out(v) ← g        # g = the new agent
      repeat d(v) times: M ← R(M, out(v)); push the new rail onto Q_v
  return (M, out(g*))
```

Every rail is pushed once and popped once, so **rails are exclusive**: a rail consumed by a gate
is never reused. Each `R` adds 2 agents and is invoked once per circuit edge; each OR adds one.

> **Theorem 1 (Size).** `|M| = 2S + 2E + G_∨`, which is linear in the size of `C`.

This is the point at which the construction handles **circuits and not merely formulas**: a
node with fan-out `d` is given `d` independent rails rather than being duplicated, so shared
subcircuits are never expanded. `verify_sharing.py` exhibits a depth-30 DAG whose formula
expansion has `2^30 ≈ 1.07 × 10^9` gates and whose market has 214 agents.

---

## 3. The gadget lemmas

### Lemma 0 (Disjoint union)

*If `M = ⨆_i M_i` then `σ_M` restricted to each component equals `σ_{M_i}`.*

*Proof.* Concatenating certificates works: let `(B^i_1, …, B^i_{t_i})` certify `σ_{M_i}`, and
order all blocks by round index, `B_s := ⨆_i B^i_s`. Condition 1 holds componentwise. For
condition 2, let `i ∈ B^c_s`. Then `R_s ⊇ B^c_s ∋ i`, so `R_s` contains a house of component `c`;
since `≻_i` ranks *every* house of component `c` above every outside house, `max_{≻_i} R_s` lies
in component `c` and equals `max_{≻_i}(R_s ∩ M_c) = σ_{M_c}(i)`. ∎

### Lemma 1 (Source)

*In `Src(b)`, `β(0) = b`.*

*Proof.* If `b = 1`, then `≻_0 = (0,1)`, so agent `0` points at its own house and forms a
self-cycle: `σ(0) = 0`. If `b = 0`, then `≻_0 = (1,0)` and `≻_1 = (0,1)`, so `0 → 1 → 0` is a
2-cycle: `σ(0) = 1 ≠ 0`. ∎

### Lemma 2 (Relay) — the key lemma

> Let `M` be a market on `[n]` with allocation `σ := σ_M`, let `out ∈ [n]`, and let
> `c := σ^{-1}(out)`. Put `M⁺ := R(M, out)`, `r := n`, `ℓ := n+1`. Then `σ_{M⁺} = σ⁺` where
>
> * **if `c = out`:** `σ⁺(i) = σ(i)` for `i < n`; `σ⁺(r) = ℓ`; `σ⁺(ℓ) = r`;
> * **if `c ≠ out`:** `σ⁺(i) = σ(i)` for `i < n, i ≠ c`; `σ⁺(c) = r`; `σ⁺(r) = out`; `σ⁺(ℓ) = ℓ`.
>
> Consequently
>
> **(a)** `β_{M⁺}(ℓ) = ¬ β_M(out)`, and
> **(b)** `β_{M⁺}(a) = β_M(a)` for **every** `a ∈ [n]`.

*Proof.* Fix a certificate `(B_1, …, B_t)` for `σ` in `M`, and let `s*` be the index with
`out ∈ B_{s*}`. Since `σ(c) = out` and `σ(B_{s*}) = B_{s*}`, also `c ∈ B_{s*}`.

Three structural observations about `M⁺`, immediate from §2.3:

* **(i)** `ℓ` is bottom-ranked in `≻⁺_i` for every `i ∈ [n]`.
* **(ii)** For `i ∈ [n]\{out}`, the order `≻⁺_i` is: the houses `≻_i`-above `out`, then `r`,
  then `out`, then the houses `≻_i`-below `out`, then `ℓ`. In particular, for any house
  `h ∈ [n]`, `h ≻_i out ⟹ h ≻⁺_i r`.
* **(iii)** `≻⁺_out` agrees with `≻_out` on `[n]` and puts `r, ℓ` at the bottom.

**Case `c = out`.** Take the certificate

```
B_1, …, B_{s*}, {r, ℓ}, B_{s*+1}, …, B_t .
```

*Condition 1.* `σ⁺` fixes each `B_s` as `σ` does, and `σ⁺({r,ℓ}) = {r,ℓ}`. ✓

*Condition 2.* Three groups.

- `s ≤ s*`, `i ∈ B_s`: here `R⁺_s = R_s ∪ {r, ℓ}`. By (i), `ℓ` is never the maximum (the set
  contains `i`). For `r`: note `out ∈ B_{s*} ⊆ R_s`, and `σ(i) = max_{≻_i} R_s`, so
  `σ(i) ⪰_i out`. If `i ≠ out` then `σ(i) ≠ out` (only `c = out` receives `out`), so
  `σ(i) ≻_i out`, whence `σ(i) ≻⁺_i r` by (ii). If `i = out` then `r, ℓ` are bottom by (iii).
  Either way `σ⁺(i) = σ(i) = max_{≻⁺_i} R⁺_s`. ✓
- the block `{r, ℓ}`: here `R⁺ = {r,ℓ} ∪ B_{s*+1} ∪ ⋯ ∪ B_t`, and `out ∉ R⁺`. Then
  `max_{≻⁺_r} R⁺ = ℓ` (as `≻⁺_r = (out, ℓ, r, …)`) and `max_{≻⁺_ℓ} R⁺ = r`. ✓
- `s > s*`, `i ∈ B_s`: `R⁺_s = R_s` and `≻⁺_i` agrees with `≻_i` on `[n]`. ✓

**Case `c ≠ out`.** Take the certificate

```
B_1, …, B_{s*−1}, B_{s*} ∪ {r}, {ℓ}, B_{s*+1}, …, B_t .
```

*Condition 1.* `σ⁺` agrees with `σ` on `B_{s*}\{c}`, and maps `c ↦ r ↦ out`. Since
`σ(B_{s*}) = B_{s*}` and `σ(c) = out`, the image of `B_{s*} ∪ {r}` is
`(B_{s*}\{out}) ∪ {r} ∪ {out} = B_{s*} ∪ {r}`. ✓ And `σ⁺(ℓ) = ℓ`. ✓

*Condition 2.*

- `s < s*`, `i ∈ B_s`: `R⁺_s = R_s ∪ {r,ℓ}`. As before `out ∈ R_s` gives `σ(i) ⪰_i out`, and
  `σ(i) = out` would force `i = c ∈ B_{s*}`, contradicting `s < s*`. So `σ(i) ≻_i out`, hence
  `σ(i) ≻⁺_i r` by (ii); and `ℓ` is bottom by (i). ✓
- `i ∈ B_{s*}\{c}`: `R⁺ = R_{s*} ∪ {r,ℓ}`. Again `σ(i) ≠ out` (only `c` gets `out`), so
  `σ(i) ≻_i out` and `σ(i) ≻⁺_i r`; for `i = out` use (iii). ✓
- `i = c`: we must show `max_{≻⁺_c}(R_{s*} ∪ {r,ℓ}) = r`. In `M`, `out = max_{≻_c} R_{s*}`, so
  every house `≻_c`-above `out` is outside `R_{s*}`. By (ii) the houses `≻⁺_c`-above `r` are
  exactly the houses `≻_c`-above `out`, all outside `R⁺`. And `r ∈ R⁺`. ✓
- `i = r`: `≻⁺_r = (out, ℓ, r, …)` and `out ∈ R_{s*} ⊆ R⁺`, so the max is `out = σ⁺(r)`. ✓
- the block `{ℓ}`: `R⁺ = {ℓ} ∪ B_{s*+1} ∪ ⋯ ∪ B_t`, and `r ∉ R⁺`. Since `≻⁺_ℓ = (r, ℓ, 0,…)`,
  the max is `ℓ`. ✓
- `s > s*`: as before. ✓

**Consequences.** (a) If `β_M(out) = 1` then `c = out`, and `σ⁺(ℓ) = r ≠ ℓ`, so
`β_{M⁺}(ℓ) = 0`. If `β_M(out) = 0` then `c ≠ out`, and `σ⁺(ℓ) = ℓ`, so `β_{M⁺}(ℓ) = 1`.
(b) In case `c = out`, `σ⁺|_{[n]} = σ`. In case `c ≠ out`, the two allocations differ only at
`c`, where `σ(c) = out ≠ c` and `σ⁺(c) = r ≠ c`, so both retention bits are `0`. ∎

**Part (b) is what makes the construction compose.** Every relay extension preserves *all*
previously established retention bits, so bits computed earlier in the compilation can never be
disturbed by later gadgets.

### Lemma 3 (Fan-out)

> Let `M` be a market, `out` an agent, and let `M^{(d)}` be the result of applying `R(·, out)`
> `d` times in succession, producing rails `(r_1,ℓ_1), …, (r_d,ℓ_d)`. Then
> `β(ℓ_k) = ¬β_M(out)` for every `k ≤ d`, and `β_{M^{(d)}}(a) = β_M(a)` for every `a ∈ [n]`.

*Proof.* Induction on `d`. The case `d = 1` is Lemma 2. For the step, apply Lemma 2 to the
market `M^{(d−1)}` and the agent `out` (which is a legitimate agent of that market): part (a)
gives `β(ℓ_d) = ¬β_{M^{(d−1)}}(out)`, and `β_{M^{(d−1)}}(out) = β_M(out)` by the inductive
hypothesis; part (b) preserves every bit already established, in particular
`β(ℓ_1), …, β(ℓ_{d−1})`. ∎

The proof needs no special argument even though the `k`-th relay extension inserts `r_k`
*above* `out` in the rows of the earlier relays `r_1, …, r_{k−1}`: Lemma 2 is stated for an
arbitrary market, and the earlier relays are simply part of it. Concretely, in the `β_M(out)=0`
case the consumer in round `k` is `r_{k−1}`, so the relays chain
`r_{k−1} ↦ r_k ↦ ⋯ ↦ out`, and every load still retains its house.

### Compiled-market invariants

Call a load house `ℓ` **unconsumed** when its rail `(r,ℓ)` is still in some queue `Q_v` of
`COMPILE`. For the current compiled market `M` and `σ := σ_M`, use these two invariants:

> **Invariant E (no envy of queued loads).** For every unconsumed rail `(r,ℓ)`, no agent
> strictly prefers `ℓ` to its assignment: `{i : ℓ ≻_i σ(i)} = ∅`.
>
> **Invariant H (holder).** If `(r,ℓ)` is an unconsumed rail produced for node `v`, then
> `σ^{-1}(ℓ) = ℓ` when `val(v)=0`, and `σ^{-1}(ℓ) = r` when `val(v)=1`.

Equivalently, H says that the load agent keeps `ℓ` exactly when the producing node has value
zero. These are invariants of compiled states, not claims about arbitrary markets with
rail-shaped preference prefixes.

### Lemma 4′ (OR combiner)

> Let `M` be a compiled market with allocation `σ = σ_M` satisfying E and H, and let
> `(r_1,ℓ_1)` and `(r_2,ℓ_2)` be two distinct unconsumed rails. Set
> `x_k := ¬β_M(ℓ_k)` and let `M⁺ := O(M,(r_1,ℓ_1),(r_2,ℓ_2))`, with new combiner `g`.
> Then:
>
> * if `x_1 ∨ x_2 = 1`, `σ_{M⁺} = σ ∪ {g ↦ g}`;
> * if `x_1 ∨ x_2 = 0`, `σ_{M⁺}` agrees with `σ` off `{ℓ_1,ℓ_2}`, while
>   `σ_{M⁺}(ℓ_1)=ℓ_2`, `σ_{M⁺}(ℓ_2)=g`, and `σ_{M⁺}(g)=ℓ_1`.
>
> Consequently `β_{M⁺}(g)=x_1∨x_2`, and
> `β_{M⁺}(a)=β_M(a)` for every `a∉{ℓ_1,ℓ_2}`.

*Proof.* Let `σ⁺` denote the allocation displayed in the statement, let
`D := D_M(σ)`, and let `D⁺ := D_{M⁺}(σ⁺)`. In each case `σ⁺` is a permutation. Since
`σ=σ_M`, Lemma C and Fact 1 imply that `D` has no cycle containing a strict edge. It therefore
suffices, again by Lemma C and Fact 1, to show the same for `D⁺`.

Only the rows of `ℓ_1,ℓ_2` change, and the row of `g` is new. For every
`i∉{ℓ_1,ℓ_2,g}`, the out-edges of `i` in `D⁺`, including their strictness, are exactly its
out-edges in `D`: its assignment is unchanged, the old houses keep their order, and `g` is
bottom-ranked. In particular such an `i` has no edge to `g`.

By E and H, before the OR step the only in-edge to `ℓ_k` is the equality edge
`ℓ_k→ℓ_k` when `x_k=0`, and the equality edge `r_k→ℓ_k` when `x_k=1`. Reading the three
modified rows against `σ⁺` gives the following exact out-edges; `s` marks strict and `w` marks
equality:

| case `(x₁,x₂)` | `out(ℓ₁)` | `out(ℓ₂)` | `out(g)` | `in(g)` |
|---|---|---|---|---|
| A `(1,1)` | `r₁` w | `r₂` w | `ℓ₁` s, `g` w | `g` |
| B `(1,0)` | `r₁` w | `r₂` s, `g` s, `ℓ₂` w | `ℓ₁` s, `g` w | `ℓ₂,g` |
| C `(0,1)` | `r₁` s, `ℓ₂` s, `ℓ₁` w | `r₂` w | `ℓ₁` s, `g` w | `g` |
| D `(0,0)` | `r₁` s, `ℓ₂` w | `r₂` s, `g` w | `ℓ₁` w | `ℓ₂` |

Suppose for contradiction that `D⁺` has a cycle with a strict edge. By the extraction argument
in Lemma C, take such a cycle simple.

**Case A (`x_1=x_2=1`).** Since `in(g)={g}`, no nontrivial simple cycle passes through `g`,
and its self-loop is an equality edge. Off `g`, the edited load rows have precisely their old
equality edges to `r_1` and `r_2`; thus the cycle lies in `D`, a contradiction.

**Case B (`x_1=1,x_2=0`).** Here `in(ℓ_2)={ℓ_2}`: E and H exclude outside strict
in-edges, while neither `ℓ_1` nor `g` points to `ℓ_2`. Hence no strict simple cycle passes
through `ℓ_2`. No cycle can then use `ℓ_2→g`, and `in(g)⊆{ℓ_2,g}` excludes `g` as well.
A strict cycle avoiding `{ℓ_2,g}` has only edges of `D`, a contradiction.

**Case C (`x_1=0,x_2=1`).** Again `in(g)={g}`, so a strict simple cycle avoids `g`.
Also `in(ℓ_1)={ℓ_1,g}`, so it avoids `ℓ_1`. The remaining in-edges to `ℓ_2` are
`ℓ_1→ℓ_2` and the equality edge `r_2→ℓ_2`. With `ℓ_1` excluded, a cycle through `ℓ_2`
must be the equality 2-cycle `r_2↔ℓ_2`; a longer simple cycle would revisit `r_2`.
Thus a strict cycle avoids all three modified agents and lies in `D`, a contradiction.

**Case D (`x_1=x_2=0`).** The exact in-edges are
`in(ℓ_1)={g}`, `in(ℓ_2)={ℓ_1}`, and `in(g)={ℓ_2}`. Therefore every simple cycle
meeting a modified agent is exactly the triangle
`ℓ_1→ℓ_2→g→ℓ_1`, whose three edges are equality edges under `σ⁺`. In particular the
strict edges `ℓ_1→r_1` and `ℓ_2→r_2` cannot lie on a simple cycle. Any strict cycle avoiding
the triangle lies in `D`, again a contradiction.

Thus `D⁺` has no cycle with a strict edge in all four cases. Lemma C and Fact 1 give
`σ⁺=σ_{M⁺}`, and the retention-bit claims follow directly from the displayed allocations. ∎

### Lemma E (preservation of E and H)

> Assume at a prefix of `COMPILE` that the already processed node outputs have their asserted
> circuit values and that E and H hold. Each next compile operation — `Src`, the initial
> disjoint union, `R`, `O`, or a NOT pop — preserves E and H. Consequently E and H hold at
> every prefix of `COMPILE` under the simultaneous induction of Theorem 2.

*Proof.* The source gadgets contain no rails, and their initial disjoint union contains no
rails, so E and H are vacuous there. We check the remaining operations.

**Relay `R(M,out)`.** Let `(r,ℓ)` be the new rail and use the allocation from Lemma 2. For the
new load house, every old agent ranks `ℓ` last and receives an old house or `r`, hence does not
strictly envy `ℓ`. Agent `r` ranks `(out,ℓ,r,…)` and receives either `out` or `ℓ`; agent `ℓ`
receives either `r` or `ℓ`. Neither strictly envies `ℓ`. For an old unconsumed load `ℓ°`, the
relative order of old houses is unchanged for every old agent whose assignment is unchanged.
In the one case where the old holder `c` of `out` changes assignment from `out` to `r`, `r` was
inserted immediately above `out`, so the set of old houses strictly above the assignment is
unchanged. The new agents rank every old load house below their assignments. Thus E is
preserved.

For H, Lemma 2 says that the new house `ℓ` is held by `r` when `β(out)=1` and by `ℓ` when
`β(out)=0`. The simultaneous bit hypothesis identifies `β(out)` with the value of the node for
which this fan-out rail is produced. Old unconsumed load houses keep their holders: the only old
house whose holder can change is `out`, and a node used as `out` is never an unconsumed load
(a load used as a NOT output has already been popped). Hence H is preserved.

**OR `O(M,(r_1,ℓ_1),(r_2,ℓ_2))`.** Lemma 4′ supplies the new allocation. The two input rails
are consumed and leave the scope of E and H. Every unmodified old agent keeps both its old row
on old houses and its assignment. From the edited rows and the four allocations in Lemma 4′,
the strict-envy sets of the three modified agents are

| agent | A `(1,1)` | B `(1,0)` | C `(0,1)` | D `(0,0)` |
|---|---|---|---|---|
| `ℓ₁` | `∅` | `∅` | `{r₁,ℓ₂}` | `{r₁}` |
| `ℓ₂` | `∅` | `{r₂,g}` | `∅` | `{r₂}` |
| `g` | `{ℓ₁}` | `{ℓ₁}` | `{ℓ₁}` | `∅` |

None of these sets contains an unconsumed load: `r_1,r_2` are relays, `g` is new, and
`ℓ_1,ℓ_2` have just been consumed. Thus E persists. Only houses `ℓ_1,ℓ_2,g` change holder,
so H persists for every rail still queued.

**NOT.** A NOT step changes neither the market nor its allocation; it only removes one rail from
a queue and designates its load as the new output. E and H therefore remain true for the
smaller set of unconsumed rails. ∎

### Erratum / history

An earlier version tried to prove the OR lemma with reordered TTC round certificates. Its Case B
certificate was invalid in 292 of 2,265 compiled Case-B instances generated by the deterministic
`attack_certificates.py` test suite. It also stated Lemma 4 for an
arbitrary market with two rail-prefixed loads; that stronger claim is false in about 17% of the
random markets tested. Lemma 4′ does not weaken either fact: it states the needed compiled-market
claim with E and H as explicit hypotheses and proves it through Lemma C, without certificates,
block orderings, deferrals, or Condition D.

### Lemma 5 (NOT is free)

> If `(r, ℓ)` is an unconsumed rail produced by `R(·, out)`, then `β(ℓ) = ¬β(out)`, with no
> modification to the market.

*Proof.* Immediate from Lemma 2(a) and Lemma 3 (the bit is preserved by all later extensions,
by Lemma 2(b) and Lemma 4′, which alters only consumed loads). ∎

---

## 4. Correctness of the reduction

> **Theorem 2 (Correctness).** Let `M` be the market produced by `COMPILE(C, b)`. Then for every
> node `v` of `C`,
> ```
> β_M( out(v) )  =  val_C(v)[b] .
> ```
> In particular `σ_M(out(g*)) = out(g*)` if and only if `C[b]` outputs `1` at `g*`.

*Proof.* We prove the correctness assertions and Lemma E's global invariant simultaneously,
inducting over the ordered compile steps. At every prefix we maintain:

1. `β(out(u))=val(u)` for every processed node `u`;
2. every rail `(r,ℓ)` still in `Q_u` satisfies `β(ℓ)=¬val(u)`; and
3. E and H hold for all rails still in queues.

*Base.* Each source has the correct output bit by Lemmas 0 and 1. Before fan-out, the source
union has no rails, so E and H are vacuous. Apply the relay case of Lemma E together with
Lemma 2 at each of the `d(s)` relay steps. Lemma 3 gives
`β(ℓ)=¬val(s)` for every resulting rail and says that earlier bits are undisturbed; Lemma E
gives E and H after each step.

*Step.* Let `v = S+j`.

- `("not", u)`: the reduction sets `out(v) := ℓ` for a rail popped from `Q_u`. By the invariant
  `β(ℓ) = ¬val(u) = val(v)`. The NOT case of Lemma E preserves E and H for the remaining
  queued rails. ✓
- `("or", u, w)`: two rails are popped, with `x_1 = ¬β(ℓ_1) = val(u)` and `x_2 = val(w)` by the
  invariant. Immediately before they are popped they satisfy E and H, so Lemma 4′ applies and
  gives `β(g) = x_1 ∨ x_2 = val(v)`. It alters no retention bit except those of `ℓ_1,ℓ_2`,
  which are consumed and never referenced again; the OR case of Lemma E preserves E and H for
  every rail left in a queue. ✓

In both cases the subsequent `d(v)` relay extensions give `β(ℓ) = ¬val(v)` for each new rail
(Lemma 3), preserve every established bit (Lemma 2(b)), and preserve E and H after each extension
(Lemma E).

There is no circularity. At a given prefix, the induction assumes both the bit assertions and
E/H only for the strictly earlier prefix. At an OR step Lemma 4′ uses those earlier E/H facts to
determine the new allocation and output bit; the OR case of Lemma E then uses that determined
allocation to prove E/H for the next prefix. At a relay step Lemma 2 determines the allocation,
while the already established output bit identifies the new holder for H. No assertion at a
prefix is used to prove itself. This closes the simultaneous induction and proves the theorem. ∎

> **Theorem 3 (Obliviousness).** The market `M` depends on `b` only through the `S` source
> gadgets: for fixed `C` and any two assignments `b, b'`, the markets `COMPILE(C,b)` and
> `COMPILE(C,b')` have the same size and identical preference lists for every agent outside
> `{0, …, 2S−1}`, and identical lists inside except for the `2` rows of each flipped source.

*Proof.* Inspect `COMPILE`. The only place `b` is read is `Src(b_s)`; and `|Src(0)| = |Src(1)| = 2`,
so all subsequent indices coincide. Every other step (`R`, `O`, the queue discipline) is a
function of the circuit topology alone. ∎

Theorem 3 is the soundness statement for a hardness reduction: the compiler provably does **not**
evaluate the circuit, because its output is independent of every intermediate gate value. All
computation happens inside TTC. (`verify_oblivious.py` confirms this on 588 market pairs.)

---

## 5. Logspace computability

For a row owner `i`, let its **birth row** be the row installed when `i` is created.  All later
changes to that row are represented by an edit log.  We use three edit symbols:

```
append(z)       append z at the bottom;
before(z,a)     remove z if present, then put z immediately above a;
after(z,a)      remove z if present, then put z immediately below a.
```

Thus `before` and `after` cover both insertion of a fresh house and the two moves in §2.4.

> **Lemma 6 (exact indexed row key).** Given `(C,b)`, an agent `i`, and a house `h`, the integer
> key `K_i(h)` defined below from the birth-key and edit tables is computable by a deterministic
> `O(log|C|)`-space machine.  It equals the number of houses above `h` in the final compiled
> row.  Moreover
> `K_i(h)<K_i(h')` if and only if the explicit compiler puts `h` above `h'` in row `i`.

*Proof.* We first give a non-circular definition of “occurs above.”  The following table is the
complete base-key definition.  In it, `B_i(h)` is evaluated on the houses present in `i`'s birth
row; `s` is a source index, `o` is the output to which a relay is attached, `r` is a relay,
`ℓ=r+1` its load, `g` is a combiner, and `ℓ_1` is its left input load.  Cases are tested from
top to bottom in each cell.

| role of `i` | role data and top two source houses | base key `B_i(h)` |
|---|---|---|
| source output `i=2s` | `t=2s` if `b_s=1`, and `t=2s+1` if `b_s=0`; `u=4s+1-t` | `0` if `h=t`; `1` if `h=u`; `2+h` otherwise |
| source auxiliary `i=2s+1` | `t=2s+1` if `b_s=1`, and `t=2s` if `b_s=0`; `u=4s+1-t` | `0` if `h=t`; `1` if `h=u`; `2+h` otherwise |
| relay `i=r` | birth row `(o,ℓ,r,[0,r)\{o})` | `0` if `h=o`; `1` if `h=ℓ`; `2` if `h=r`; `3+h` otherwise |
| load `i=ℓ=r+1` | birth row `(r,ℓ,[0,r))` | `0` if `h=r`; `1` if `h=ℓ`; `2+h` otherwise |
| combiner `i=g` | birth row `(ℓ_1,g,[0,g)\{ℓ_1})` | `0` if `h=ℓ_1`; `1` if `h=g`; `2+h` otherwise |

The source “otherwise” case is exactly the increasing-index outsider suffix of the disjoint
union (§2.2).  The other four rows are exactly the new-agent rows of §2.3 and §2.4.  Hence, on
birth-row houses, `B_i(h)<B_i(h')` exactly when `h` is above `h'` at birth.

The complete per-row edit log is also tabulated, in forward construction order.  “Existing”
means present immediately before the extension; a newly created relay, load, or combiner uses
its birth row above and receives none of its own extension's edits.

| compile operation | row owner `i` | edits to row `i`, in order |
|---|---|---|
| `R(M,o)`, fresh `(r,ℓ)` | existing `i=o` | `append(r)`, `append(ℓ)` |
| `R(M,o)`, fresh `(r,ℓ)` | existing `i≠o` | `before(r,o)`, `append(ℓ)` |
| `O(M,(r_1,ℓ_1),(r_2,ℓ_2))`, fresh `g` | existing `i=ℓ_1` | `append(g)`, `after(ℓ_2,r_1)` |
| same OR extension | existing `i=ℓ_2` | `append(g)`, `after(g,r_2)` |
| same OR extension | other existing `i` | `append(g)` |

This is a literal transcription of §2.3–§2.4: in particular, the first OR edit moves the
already present `ℓ_2`, while the second moves the just-appended `g`.

Set `P_i(x,x):=false`.  For distinct houses define `P_i(x,y)` by scanning the edits affecting
row `i` from newest to oldest, maintaining two current labels `(x',y')`, initially `(x,y)`.
For the current edit involving `z` and (where applicable) anchor `a`, use this table:

| reversed edit | if neither label is `z` | if `(x',y')=(z,a)` | if `(x',y')=(a,z)` | all other cases with a label `z` |
|---|---|---|---|---|
| `append(z)` | continue | — | — | return `false` if `x'=z`, and `true` if `y'=z` |
| `before(z,a)` | continue | return `true` | return `false` | replace every `z` by `a` and continue |
| `after(z,a)` | continue | return `false` | return `true` | replace every `z` by `a` and continue |

If no edit returns an answer, set `P_i(x,y):=[B_i(x')<B_i(y')]`.  This is an explicit
definition, not an appeal to the final row.  Finally define the promised unary sort key by

```
K_i(h) := Σ_{x=0}^{n-1} [P_i(x,h)].
```

We now prove exactness.  For a total order `L`, appending `z` makes every old item precede `z`.
Moving or inserting `z` immediately before `a` makes `z<a`; against every other item, `z` has
the same comparison as `a`.  The analogous statement after `a` has `a<z`.  These are exactly
the three rows of the reverse table.  Induction backwards over the edit log therefore reduces
every final-row comparison to the corresponding birth-row comparison without changing its
truth value.  A label for a post-birth house is either decided at its reverse `append` or is
first replaced by the older anchor of a later `before`/`after`, so only birth-row labels reach
the base case.  The base-key table proves that last comparison.  Thus `P_i(x,y)` is exactly
the compiler's final-row order.  Since that row is a permutation, its predecessor counts are
the distinct integers `0,…,n−1`, proving the asserted equivalence for `K_i`.

It remains to prove the space bound rather than merely assert it.  The transducer uses at most
**22 `O(log|C|)` counters**, with the following fixed allocation:

| counters | contents |
|---|---|
| 1–6 | output size `n`; query `i,p`; candidate `h`; predecessor candidate `x`; predecessor count |
| 7–8 | the two current labels `x',y'` during reverse comparison |
| 9–12 | construction-event ordinal; node index; gate index; outgoing-edge occurrence |
| 13–16 | current out-degree; running next-agent index; number of preceding edges; number of preceding OR gates |
| 17–20 | owner/producer node; edited house `z`; anchor `a`; birth cutoff |
| 21–22 | one scratch agent/house index and one scratch scan tally |

The operation kind, agent role, gate port (left/right), and inclusive/exclusive scan choices are
finite-control flags, not counters.  Every counter is bounded by `n+|C|=O(|C|)`.

Here is the corresponding scan algorithm.  A pass over the gate list counts edges and OR gates,
giving `n=2S+2E+G_∨`.  Re-scanning nodes in compiler order while maintaining the next-agent
index identifies `i`'s role and constant-size role data.  An out-degree is counted by scanning
all gate ports.  The rail used at a port is found by counting earlier occurrences of the same
producer; FIFO makes occurrence `q` use rail `q`.  Consequently each edit-log entry, including
its `z` and `a`, is regenerated on demand while construction events are scanned backwards.
No queue, out-degree array, node table, edit list, preference row, or recursion stack is stored.
The reverse table then computes `P_i(x,h)` with counters 7–22, and the scan over `x` computes
`K_i(h)`.  The outer query counters 1–6 remain live.  Rescanning increases time only
polynomially and does not increase space. ∎

> **Lemma 7 (rank-by-counting).** Given `(i,p)`, the `p`-th house in `i`'s compiled preference
> row is computable in `O(log|C|)` space.

*Proof.* Scan candidate houses `h=0,…,n−1`, compute `K_i(h)` by Lemma 6, and output the unique
`h` with `K_i(h)=p`.  Uniqueness and correctness follow because the keys are exactly the ranks
`0,…,n−1`.  The scan reuses the 22 counters above; it never stores the keys or a sorted row. ∎

> **Theorem 4.** `COMPILE` is computable in logarithmic space.  Precisely, a deterministic
> transducer with read-only access to `(C,b)` and `O(log|C|)` worktape streams the explicit
> market and designated agent of the OWN-HOUSE-TTC instance.

*Proof.* Compute `n`, then iterate `(i,p)` in lexicographic order and invoke Lemma 7.  The
designated `out(g*)` is computed by the same scans: it is `2g*` for a source, the appropriate
combiner index for an OR, and the consumed input rail's load for a NOT.  The output tape is
write-only, so its length does not count as work space.  Theorem 2 supplies
`C[b]=1` if and only if the designated agent retains its house. ∎

`transducer.py` implements the base-key table, reverse-edit comparison, unary `key(i,h)`, and
rank selection.  Its strengthened self-test checks `key(i,h)` directly (six spread-out ranks per
row by default, or every rank with `--all-keys`) in addition to reconstructing every complete
row from the comparison primitive.  `verify_transducer.py` independently checks every final
indexed answer on its sampled markets and checks that the object retains no derived instance
state.  These are implementation checks, not measurements of Python interpreter space; the
space bound is the machine proof above.

The strengthened key test was run after this edit with the deliberately recorded bounds below:

```
$ python3 -u transducer.py --random 100 --max-random-sources 4 --max-random-gates 6 --max-adversarial-depth 4 --skip-exhaustive --all-keys
INDEXED_LOGSPACE_TRANSDUCER markets=106 exhaustive=0 random=100 adversarial=6 largest_market=31 cells=37476 key_checks=37476 key_role_checks=source_output:4928,source_auxiliary:4928,relay:11754,load:11754,combiner:4112 mismatches=0
```

Here `key_checks` counts calls checked directly against the explicit compiler's inverse row;
`key_role_checks` records that all five rows of the role table were exercised; and `cells`
counts cells in rows reconstructed independently from the comparison primitive.  In this run
`key_checks=cells`, so every agent-house key was checked.  The run is sampled rather than
exhaustive over circuits, and is evidence about the implementation only, not a substitute for
the proof of Lemmas 6–7.

---

## 6. Main theorem

> **Theorem 5.** OWN-HOUSE-TTC is **P-hard** under logspace many-one reductions. Since TTC runs
> in polynomial time, OWN-HOUSE-TTC is **P-complete**.
>
> **Corollary 5.1.** OWN-HOUSE-TTC ∈ NC if and only if P = NC. In particular, computing the
> strict core of a Shapley–Scarf housing market is not in NC unless P = NC.
>
> **Corollary 5.2.** Since CC ⊆ P, the strict core is not computable in CC unless CC = P.

*Proof.* Theorem 2 gives `x ∈ CVP ⟺ COMPILE(x) ∈ OWN-HOUSE-TTC`; Theorem 4 gives that `COMPILE`
is logspace; Fact 3 gives P-hardness of CVP; and logspace many-one reductions compose. TTC on
`n` agents terminates in at most `n` rounds, each polynomial, so the problem lies in P.
Corollary 5.1 follows because NC is closed under logspace many-one reductions. ∎

**Why the reduction must be logspace.** Under *polynomial-time* many-one reductions every
problem in P is trivially complete for P — the reduction can solve the instance itself and emit
a fixed yes/no instance — so such a claim would be vacuous. Theorem 4 is therefore not a
technicality but the substance of the hardness result, and Theorem 3 is its companion: together
they say the reduction is far too weak to have done the work itself.

---

## 7. Verification and remaining review

**Proof status.** The Condition D erratum is resolved in this document. Lemma 4′ is proved from
E and H via Lemma C; Lemma E proves preservation at every compile operation; and Theorem 2
carries correctness, E, and H in one simultaneous induction. There is no remaining Condition D
assumption.

All six `verify_*.py` scripts in this directory were rerun after this edit. The complete output
of that run is preserved in `verification_all.log`; its result-bearing lines are reproduced
verbatim here:

```
===== verify_condition_d_closure.py =====
PART1 exhaustive n=3: 1296 (market, allocation) pairs, brute-blocking == strict-cycle == (sigma==TTC)
PART1 random n=4..6: 43920 additional (market, allocation) pairs, 0 disagreements
PART2 exhaustive: markets=6394
PART2 totals: {'markets': 6800, 'largest': 226, 'E_checks': 129501, 'relay_steps': 36788, 'case_00': 4871, 'case_01': 2209, 'case_10': 2343, 'case_11': 5730}
PART2 all four OR cases exercised; all invariant checks passed
PART3 PROOF.md structure: Lemma C, Lemma 4′ cases A-D, Lemma E, simultaneous induction present
PART3 obsolete Condition D proof and invalid Case B certificate absent; erratum count matches live attack_certificates.py (292/2265)
ALL CHECKS PASSED
===== verify_not_lfmm_type.py =====
compiled markets           : 200
above-endowment pairs      : 13756
ASYMMETRIC pairs           : 8690
symmetric pairs            : 5066
max top-choice in-degree   : 2  (edge-induced markets: <= 1 per edge)
VERDICT: OUTSIDE the LFMM-type image — no CC = P collapse is implied
===== verify_oblivious.py =====
markets compared: 588   input-dependent-wiring violations: 0
  -> reduction is OBLIVIOUS (topology-only wiring)
  gates   depth   agents   wrong
     10       5       55       0
     25      10      109       0
     50      11      222       0
    100      19      409       0
VERDICT: REDUCTION IS SOUND AND OBLIVIOUS
===== verify_reduction.py =====
random OR/NOT DAGs compiled + evaluated: 400
node-level predicate mismatches: 0
max fan-out seen: 7  (fan-out>1 is what makes it a CIRCUIT)
fan-out histogram: {1: 60, 2: 119, 3: 121, 4: 70, 5: 20, 6: 9, 7: 1}
VERDICT: REDUCTION CONFIRMED under an independent TTC + evaluator
===== verify_sharing.py =====
 depth  gates   agents   formula size  wrong
     2      4       18              4      0
     4      8       32             16      0
     8     16       60            256      0
    12     24       88           4096      0
    16     32      116          65536      0
    20     40      144        1048576      0
    25     50      179       33554432      0
    30     60      214     1073741824      0
VERDICT: SHARING IS REAL -- market size linear in DAG size, so this is CIRCUITS not formulas
===== verify_transducer.py =====
markets checked      : 60  (largest 24 agents)
table cells compared : 12583
mismatches           : 0
non-input state held : 0 field(s) beyond bits/gates
VERDICT: TRANSDUCER AGREES WITH THE COMPILER AND HOLDS NO MARKET-SIZED STATE
===== ALL SIX VERIFICATION SCRIPTS PASSED =====
```

**Formalisation.** Nothing here has been checked by a proof assistant. Lemmas C, 2, 4′, and E
are finite combinatorial statements and are plausible targets for Lean or Coq; formalisation is
additional assurance, not an unresolved hypothesis of this proof.

**Positioning — resolved.** Since CC ⊆ P and Zheng–Garg reduce the CC-complete problem LFMM
*into* TTC, a referee will reasonably ask why TTC escapes CC when LFMM does not. `README.md`
§"Why TTC escapes CC when LFMM does not" now answers this: the obstruction that kept LFMM
P-completeness open since Anderson & Mayr (1984) is **fan-out**, and a TTC top-choice graph
supplies it — functional out-degree 1, but unbounded in-degree. The dual risk (that the compiled
markets are themselves LFMM-type, which would force CC = P and so refute the proof) is tested by
`verify_not_lfmm_type.py`: 63% of above-endowment pairs are asymmetric, so the markets lie
outside the image of the edge-induced construction.

**Uniformity is where review will concentrate — §5 has been written up accordingly.** Under
polynomial-time reductions the theorem is vacuous, so this is the first thing a referee will
probe. §5 now tabulates the row-key function per agent role, states an explicit budget of 22
`O(log|C|)` counters, and proves rank-by-counting (Lemma 7) rather than asserting it; the
transducer agrees with the compiler on 12,583 table cells while retaining no market-sized state.

What remains genuinely open here: the space bound is a proof about the algorithm, **not a
machine-checked bound**. A Lean/Coq formalisation of §5 — or of Lemma C and Lemma E, which are
short, finite and purely combinatorial — is the natural next hardening step, and no such
formalisation exists yet.

---

## References

- L. Shapley and H. Scarf, *On cores and indivisibility*, J. Math. Econ. 1(1):23–37, 1974.
- A. Roth and A. Postlewaite, *Weak versus strong domination in a market with indivisible
  goods*, J. Math. Econ. 4(2):131–137, 1977.
- R. E. Ladner, *The circuit value problem is log space complete for P*, SIGACT News 7(1):18–20,
  1975.
- X. Zheng and V. K. Garg, *Parallel and Distributed Algorithms for the Housing Allocation
  Problem*, OPODIS 2019, LIPIcs 153, 23:1–23:16. doi:10.4230/LIPIcs.OPODIS.2019.23
- J. H.-Y. Chiang, I. Damgård, C. Orlandi, M. Pancholi and M. Simkin, *Securely Computing One-Sided
  Matching Markets*, Financial Cryptography 2025. ePrint 2024/1657.
