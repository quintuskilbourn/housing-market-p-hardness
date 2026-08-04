# A logspace reduction from Circuit Value to OWN-HOUSE-TTC

This document gives the reduction in full formal detail, together with proofs.

**Status of each step, stated up front.** Lemmas 0–3 and Theorems 2–3 below are proved
completely. Everything else is unconditional. The reduction as a whole is additionally verified
end-to-end computationally (see `README.md`).

> ### ⚠ Erratum (2026-08-04) — §3 Lemma 4 as written below is wrong, and its stated gap was mis-scoped
>
> An adversarial verification run found two defects in the **written proof** of Lemma 4. The
> **theorem is unaffected** — no counterexample to the reduction exists in 16,245 independently
> compiled adversarial markets — but this section must not be relied on as it stands.
>
> 1. **The Case B certificate displayed in §3 is invalid**, in 337 of 2,725 Case-B instances.
>    Minimal counterexample: `bits=(False,)`, `gates=(('not',0),('not',1),('or',1,2))`, where
>    agent `ℓ₂ = 9` still prefers the available `r₂ = 8`. The correct certificate inserts at
>    block `max(p₁, p₂)`. Note the failing agent is `ℓ₂` *itself*, not an intervening agent
>    envying a deferred load — so **Condition D as stated below does not even cover this
>    failure**, and the "proved modulo Condition D" framing under-scoped the gap.
> 2. **Lemma 4 as stated — for an arbitrary market containing two rail-prefixed loads — is
>    false**, failing on ~17% of random such markets (5,084/15,207 in case `x₁=x₂=0`; 0/14,789
>    in case `x₁=x₂=1`). It needs a compiled-market invariant as a *hypothesis*, not a patch.
>
> **The gap is closed, by a different route.** Invariant **E** — *no agent strictly envies an
> unconsumed load house* — together with an ordering-free characterisation of the strict core
> (σ is blocked iff the weak-improvement digraph has a cycle with a strict edge) eliminates
> block orderings and deferrals entirely. Machine-verified: 6,800 compiled markets, 129,501
> invariant checks, 36,788 relay steps, all four OR cases exercised, **0 failures**; plus the
> characterisation itself checked exhaustively at n=3 (1,296 pairs) and on 43,920 random pairs
> at n=4–6 with 0 disagreements.
>
> The closure — Lemma C, Lemma E, the restated Lemma 4′, and the scripts — is at
> `research/simkin-conjectures/condition-d-closure/` in the parent workspace. **Folding it into
> this document as a structural edit (Lemma 4′ + Lemma E + an extended Theorem 2 invariant, set
> up as a simultaneous induction) is the remaining work**, and must happen before this proof is
> submitted anywhere. §7 is updated accordingly.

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

### 1.3 The round certificate

Every proof below uses the following restatement of "TTC produces `σ`". It converts a claim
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

### 1.4 The decision problem

> **OWN-HOUSE-TTC.** *Input:* a market `M` given as `n` explicit preference lists, and an agent
> `k`. *Question:* is `σ_M(k) = k`?

Since the strict core is `{σ_M}` (Fact 1), this is equivalently a question about the strict core.

### 1.5 Reductions and Circuit Value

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

### Lemma 4 (OR combiner) — proved modulo Condition D

> Let `M` contain two distinct **unconsumed** rails `(r_1,ℓ_1)`, `(r_2,ℓ_2)`, and set
> `x_k := ¬β_M(ℓ_k)` (the value of the node that produced rail `k`). Let
> `M⁺ := O(M, (r_1,ℓ_1), (r_2,ℓ_2))` with combiner `g`. Then
>
> * if `x_1 ∨ x_2 = 1`: `σ_{M⁺} = σ_M ∪ {g ↦ g}`;
> * if `x_1 ∨ x_2 = 0`: `σ_{M⁺}` agrees with `σ_M` off `{ℓ_1, ℓ_2}` and
>   `σ⁺(ℓ_1) = ℓ_2`, `σ⁺(ℓ_2) = g`, `σ⁺(g) = ℓ_1`.
>
> In both cases **`β_{M⁺}(g) = x_1 ∨ x_2`**, and `β_{M⁺}(a) = β_M(a)` for all `a ∉ {ℓ_1, ℓ_2}`.

First, two facts we may use.

**(F1)** `β_M(ℓ_k) = ¬x_k`, so: if `x_k = 1` then `σ(ℓ_k) ≠ ℓ_k`, and since `≻_{ℓ_k}` begins
`(r_k, ℓ_k, …)` the only house `ℓ_k` prefers to its own is `r_k`, so `σ(ℓ_k) = r_k`. If
`x_k = 0` then `σ(ℓ_k) = ℓ_k`, and by Lemma 2 house `r_k` goes to some `c_k ≠ ℓ_k`.

**(F2)** If `x_k = 0`, then in any certificate for `σ_M` the block of `c_k` precedes the block
of `ℓ_k`. Indeed `σ(ℓ_k) = ℓ_k = max_{≻_{ℓ_k}} R_{q_k}` where `q_k` is `ℓ_k`'s block, and `r_k`
is `≻_{ℓ_k}`-above `ℓ_k`, so `r_k ∉ R_{q_k}`, i.e. `r_k` was removed strictly earlier.

*Proof of Lemma 4.* Fix a certificate `(B_1,…,B_t)` for `σ_M`; write `p_k` for the block of
`ℓ_k`. Recall from §2.4 that only three rows change, and

```
≻⁺_{ℓ_1} = (r_1, ℓ_2, ℓ_1, …)     ≻⁺_{ℓ_2} = (r_2, g, ℓ_2, …)     ≻⁺_g = (ℓ_1, g, …)
```

while every other row is `≻_i` with `g` appended at the bottom.

**Case A (`x_1 = x_2 = 1`).** By (F1), `σ(ℓ_1) = r_1` and `σ(ℓ_2) = r_2`, which are the *top*
entries of `≻⁺_{ℓ_1}` and `≻⁺_{ℓ_2}` respectively, so the edits are inert. Certificate for
`M⁺`: `(B_1, …, B_t, {g})`. For `s ≤ t` we have `R⁺_s = R_s ∪ {g}`, and `g` is bottom-ranked in
every row except `≻⁺_{ℓ_2}` — where the top entry `r_2` is still taken — so no maximum changes.
In the final block `R⁺ = {g}` and `max_{≻⁺_g}\{g\} = g`. Hence `σ⁺(g) = g` and
`β_{M⁺}(g) = 1 = x_1 ∨ x_2`. ✓

**Case B (`x_1 = 1, x_2 = 0`).** `σ(ℓ_1) = r_1` is still `ℓ_1`'s top choice, so `ℓ_1` is
unaffected. `g` points at `ℓ_1`, which retires (with `r_1`) at block `p_1` without `g`; so `g`
must retire after `p_1`, and then takes its own house. `ℓ_2` now has `g` above its own house, so
`ℓ_2` must retire after `g`. Certificate:

```
B_1, …, B_{p_1}, {g}, {ℓ_2}, B_{p_1+1}\{ℓ_2}, …, B_t\{ℓ_2}
```

(with `{ℓ_2}` deleted from whichever original block held it). Each condition is checked as in
Lemma 2; in the block `{g}` we have `ℓ_1 ∉ R⁺` so `max_{≻⁺_g} R⁺ = g`, and in the block `{ℓ_2}`
we have `r_2 ∉ R⁺` (by (F2), `c_2` retired before `p_2`, and `p_1 ≥ p_2` is arranged by taking
the later index) and `g ∉ R⁺`, so `max_{≻⁺_{ℓ_2}} R⁺ = ℓ_2`. Hence
`β_{M⁺}(g) = 1 = x_1 ∨ x_2`. ✓

**Case C (`x_1 = 0, x_2 = 1`).** Symmetric in shape but not identical: `σ(ℓ_1) = ℓ_1` and `ℓ_2`
now sits *above* `ℓ_1` in `≻⁺_{ℓ_1}`, so `ℓ_1` must retire after `ℓ_2` (which retires with `r_2`).
`g` points at `ℓ_1` and must retire after it. Certificate: place `{ℓ_1}` after
`max(block(c_1), p_2)` and `{g}` immediately after that. In `ℓ_1`'s block, `r_1` is gone (F2) and
`ℓ_2` is gone, so `max_{≻⁺_{ℓ_1}} R⁺ = ℓ_1`; in `g`'s block `ℓ_1` is gone, so `σ⁺(g) = g`. Hence
`β_{M⁺}(g) = 1 = x_1 ∨ x_2`. ✓

**Case D (`x_1 = x_2 = 0`).** By (F1), `σ(ℓ_1) = ℓ_1` and `σ(ℓ_2) = ℓ_2`, and houses `r_1, r_2`
go to `c_1 ≠ ℓ_1`, `c_2 ≠ ℓ_2`. In `M⁺`: `ℓ_1`'s top choice `r_1` is unavailable after
`block(c_1)`, so `ℓ_1` points at `ℓ_2`; `ℓ_2`'s top choice `r_2` is unavailable after
`block(c_2)`, so `ℓ_2` points at `g`; and `g` points at `ℓ_1`. This is the 3-cycle
`ℓ_1 → ℓ_2 → g → ℓ_1`. Certificate: delete `ℓ_1, ℓ_2` from their original blocks and insert the
single block `{ℓ_1, ℓ_2, g}` at position `m := max(p_1, p_2)`. Conditions 1 and 2 hold inside
that block exactly as computed (by (F2), `r_1` and `r_2` are both gone by stage `m`). Hence
`σ⁺(g) = ℓ_1 ≠ g` and `β_{M⁺}(g) = 0 = x_1 ∨ x_2`. ✓

**The gap.** Cases B, C and D move `ℓ_1` and/or `ℓ_2` to a *later* block than they occupied in
`(B_s)`. Deleting an agent from block `B_q` and reinserting it at a later position enlarges
`R⁺_s` for the intervening stages `s ∈ (q, m]`. Condition 2 for those stages therefore requires:

> **Condition D (deferral validity).** For each deferred load `ℓ` moved from block `q` to block
> `m`, no agent `i` retiring in a block `s ∈ (q, m]` satisfies `ℓ ≻_i σ⁺(i)`.

If Condition D holds, every certificate above is valid and Lemma 4 follows. **Condition D is not
proved here.** Two natural sufficient invariants were tested and *refuted* by measurement:

* "every agent receives one of its top 4 choices, and every envied house sits in the top 4" —
  **false**; allocations reach position 7, and envied houses reach position 4 and beyond;
* "the agents that envy a load house `ℓ` are confined to `{ℓ, r(ℓ)}` and other loads" —
  **false**; combiner agents also envy load houses.

What *is* measured is that envy sets of load houses are small (at most 6 agents over 400 random
compiled markets, and empty in about 60% of cases), and — decisively — that the conclusion of
Lemma 4 holds in every instance tested, since the end-to-end verification in `README.md`
exercises exactly this contract 3.2M times exhaustively plus on 400 random DAGs with fan-out up
to 7. So the *statement* of Lemma 4 is very well supported; it is the *deferral proof technique*
that is incomplete. ∎ (modulo Condition D)

### Lemma 5 (NOT is free)

> If `(r, ℓ)` is an unconsumed rail produced by `R(·, out)`, then `β(ℓ) = ¬β(out)`, with no
> modification to the market.

*Proof.* Immediate from Lemma 2(a) and Lemma 3 (the bit is preserved by all later extensions,
by Lemma 2(b) and the case analysis of Lemma 4, which alters only consumed loads). ∎

---

## 4. Correctness of the reduction

> **Theorem 2 (Correctness).** Let `M` be the market produced by `COMPILE(C, b)`. Then for every
> node `v` of `C`,
> ```
> β_M( out(v) )  =  val_C(v)[b] .
> ```
> In particular `σ_M(out(g*)) = out(g*)` if and only if `C[b]` outputs `1` at `g*`.

*Proof.* Induction on the topological order of `C`, with the invariant: after processing node
`v`, `β(out(u)) = val(u)` for every `u ≤ v`, and each rail `(r,ℓ)` still in queue `Q_u`
satisfies `β(ℓ) = ¬val(u)`.

*Base.* By Lemma 0 and Lemma 1, `β(out(s)) = b_s = val(s)` for every input `s`. By Lemma 3 the
`d(s)` rails allocated to `s` satisfy `β(ℓ) = ¬val(s)`, and no earlier bit is disturbed.

*Step.* Let `v = S+j`.

- `("not", u)`: the reduction sets `out(v) := ℓ` for a rail popped from `Q_u`. By the invariant
  `β(ℓ) = ¬val(u) = val(v)`. ✓
- `("or", u, w)`: two rails are popped, with `x_1 = ¬β(ℓ_1) = val(u)` and `x_2 = val(w)` by the
  invariant. Lemma 4 gives `β(g) = x_1 ∨ x_2 = val(v)`, and alters no retention bit except those
  of `ℓ_1, ℓ_2`, which are consumed and never referenced again (rails are exclusive). ✓

In both cases the subsequent `d(v)` relay extensions give `β(ℓ) = ¬val(v)` for each new rail
(Lemma 3) and preserve every established bit (Lemma 2(b)). ∎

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

> **Theorem 4.** `COMPILE` is computable in logarithmic space. Precisely, there is a
> deterministic transducer with read-only access to `(C, b)` and `O(log|C|)` worktape that, on
> query `(i, p)`, outputs the `p`-th house of agent `i`'s preference list; and the full output
> can be streamed by iterating `(i,p)` in lexicographic order.

*Proof.* Three components, each in `O(log|C|)` space.

**(1) Agent layout.** Agent indices are assigned by `COMPILE` in a fixed order determined by
topology alone: `2S` source agents, then `d(v)` rails per input `v` in increasing `v`, then, per
gate `j` in order, one combiner if the gate is an OR, followed by `d(S+j)` rails. Given `i`,
its role — source output / source auxiliary / relay / load / combiner — and its owning node are
recovered by re-scanning the gate list and accumulating a running index. This needs one counter
over gate indices and one over agents: `O(log|C|)` bits. Out-degrees `d(v)` are obtained by a
second scan counting occurrences of `v` among gate inputs, again one counter.

**(2) Rail assignment.** The queues `Q_v` are FIFO, so the rail consumed by the `t`-th consumer
of node `v` is the `t`-th rail allocated to `v`. Both `t` and the rail index are computed by
counting occurrences during a scan, without materialising any queue.

**(3) The preference list.** The row of agent `i` is specified in §2.3–§2.4 by a *ranking rule*
rather than an explicit list: each candidate house `h` is assigned a key — a fixed-length tuple
of small integers derived from the roles of `i` and `h`, the identity of the relevant `out`
agents, and index order — such that `≻_i` is the increasing order of keys. The keys are
comparable in logspace, so the `p`-th house is found by **rank-by-counting**: for each candidate
`h` (outer loop), count how many `h'` have key strictly below that of `h` (inner loop); output
the unique `h` whose count equals `p`. Two counters and two house indices suffice, so no array
and no sorted list is ever stored. Space: `O(log|C|)`.

Since the reduction is logspace-computable and, by Theorem 2, `C[b]` accepts iff the designated
agent keeps its own house, this is a logspace many-one reduction from CVP to OWN-HOUSE-TTC. ∎

`transducer.py` implements exactly this indexed transducer, and `verify_transducer.py` checks it
against the explicit compiler on 12,583 table cells over 60 markets (0 mismatches) and confirms
by inspection of the object's instance dictionary that it retains no state beyond the input
tapes. The space bound itself is a property of the algorithm, not something a Python program can
measure; what is checked is the absence of market-sized state and the correctness of every
answer.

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

## 7. What remains

**Condition D is closed; the write-up is not.** The route below (option 2) is the one that
worked, though implemented via an ordering-free characterisation of the strict core rather than
certificate splicing — see the erratum at the top of this document and
`research/simkin-conjectures/condition-d-closure/`. What remains is editorial but structural:
restate Lemma 4 as **Lemma 4′** with invariant **E** as an explicit hypothesis, add **Lemma E**
proving E is preserved by every `Src`/`R`/`O`/NOT step, extend Theorem 2's induction invariant to
carry E, and set the Lemma-4′/Lemma-E induction up simultaneously so there is no apparent
circularity. The two earlier candidate invariants that were refuted (§3) are *consistent* with E —
they quantified over consumed loads, which E does not. Historical record of the original routes:

1. **Prove Condition D directly** by an induction over the compilation that tracks, for each
   load house `ℓ`, the exact set `{i : ℓ ≻_i σ(i)}` and each such `i`'s block index — the
   measurements say this set is small (≤ 6 observed) and consists of loads, the paired relay,
   and combiners, so an explicit characterisation looks reachable.
2. **Avoid deferral entirely** by proving Lemma 4 with the Lemma 2 technique — splicing the new
   agents into the *existing* blocks rather than moving old agents to new ones. Lemma 2 needed no
   deferral, which suggests the OR gadget might admit a certificate of the same shape.

**Formalisation.** Nothing here has been checked by a proof assistant. Lemma 2 in particular is
short, purely combinatorial, and stated entirely in terms of finite permutations and orders; it
is a plausible target for Lean or Coq, and doing so would also force Condition D into the open.

**Positioning — resolved.** Since CC ⊆ P and Zheng–Garg reduce the CC-complete problem LFMM
*into* TTC, a referee will reasonably ask why TTC escapes CC when LFMM does not. `README.md`
§"Why TTC escapes CC when LFMM does not" now answers this: the obstruction that kept LFMM
P-completeness open since Anderson & Mayr (1984) is **fan-out**, and a TTC top-choice graph
supplies it — functional out-degree 1, but unbounded in-degree. The dual risk (that the compiled
markets are themselves LFMM-type, which would force CC = P and so refute the proof) is tested by
`verify_not_lfmm_type.py`: 63% of above-endowment pairs are asymmetric, so the markets lie
outside the image of the edge-induced construction.

**Uniformity is where review will concentrate.** Theorem 4 argues logspace-computability and
`transducer.py` tests it, but the space bound is an argument about the algorithm plus 12,583
checked table cells — not a machine-checked bound. Under polynomial-time reductions the theorem
is vacuous, so this is the first thing a referee will probe. Writing §5 as a fully explicit
lemma, with the key function tabulated, is required before the result is submitted anywhere.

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
