"""Exact weak-core enumeration for Shapley-Scarf housing markets.

Uses the cycle characterisation (proved in Lean, Simkin/WeakCoreCycle.lean):

    sigma is in the weak core  <=>  the improvement digraph G_sigma is acyclic,
    where  i -> j  iff agent i strictly prefers house j to sigma(i).

A market is given as prefs[i] = tuple of houses, most preferred first.
Houses and agents are both 0..n-1; agent i owns house i.
"""
from __future__ import annotations

import itertools
import random
from typing import Iterable, Sequence


def rank_matrix(prefs: Sequence[Sequence[int]]) -> list[list[int]]:
    """rank[i][h] = position of house h in agent i's list (lower = better)."""
    n = len(prefs)
    rank = [[0] * n for _ in range(n)]
    for i, row in enumerate(prefs):
        for pos, h in enumerate(row):
            rank[i][h] = pos
    return rank


def improvement_edges(rank: list[list[int]], sigma: Sequence[int]) -> list[int]:
    """Bitmask adjacency of G_sigma: bit j of out[i] iff i strictly prefers j to sigma(i)."""
    n = len(sigma)
    out = []
    for i in range(n):
        cur = rank[i][sigma[i]]
        m = 0
        for j in range(n):
            if rank[i][j] < cur:
                m |= 1 << j
        out.append(m)
    return out


def is_acyclic(out: list[int]) -> bool:
    """Kahn's algorithm on a bitmask digraph."""
    n = len(out)
    indeg = [0] * n
    for i in range(n):
        m = out[i]
        while m:
            b = m & -m
            indeg[b.bit_length() - 1] += 1
            m ^= b
    stack = [i for i in range(n) if indeg[i] == 0]
    seen = 0
    while stack:
        i = stack.pop()
        seen += 1
        m = out[i]
        while m:
            b = m & -m
            j = b.bit_length() - 1
            indeg[j] -= 1
            if indeg[j] == 0:
                stack.append(j)
            m ^= b
    return seen == n


class NotAnAllocation(ValueError):
    """Raised when a candidate 'allocation' is not a permutation of the houses."""


def check_permutation(sigma: Sequence[int], n: int) -> None:
    """The weak core is a set of PERMUTATIONS. A candidate that assigns the same
    house twice (or an out-of-range house) is not an allocation at all and must be
    rejected loudly -- never silently accepted by the acyclicity test."""
    if len(sigma) != n:
        raise NotAnAllocation(f"length {len(sigma)} != n={n}: {sigma!r}")
    if sorted(int(x) for x in sigma) != list(range(n)):
        raise NotAnAllocation(f"not a permutation of 0..{n-1}: {sigma!r}")


def in_weak_core(rank: list[list[int]], sigma: Sequence[int]) -> bool:
    """Referee. Raises NotAnAllocation if sigma is not a permutation -- callers
    must not be able to 'pass' by returning a non-allocation."""
    check_permutation(sigma, len(rank))
    return is_acyclic(improvement_edges(rank, sigma))


def weak_core(prefs: Sequence[Sequence[int]]) -> list[tuple[int, ...]]:
    """All weak-core allocations (brute force over permutations)."""
    n = len(prefs)
    rank = rank_matrix(prefs)
    return [s for s in itertools.permutations(range(n)) if in_weak_core(rank, s)]


def ttc(prefs: Sequence[Sequence[int]]) -> tuple[int, ...]:
    """Top Trading Cycles -> the unique strong-core allocation. Also returns nothing
    about rounds; use ttc_rounds for that."""
    return ttc_rounds(prefs)[0]


def ttc_rounds(prefs: Sequence[Sequence[int]]) -> tuple[tuple[int, ...], int]:
    """TTC allocation plus the number of rounds (= sequential depth of the classic algorithm)."""
    n = len(prefs)
    remaining = set(range(n))
    sigma = [None] * n
    rounds = 0
    while remaining:
        rounds += 1
        # each remaining agent points at its favourite remaining house
        top = {}
        for i in remaining:
            for h in prefs[i]:
                if h in remaining:
                    top[i] = h
                    break
        # find all cycles in this functional graph
        removed = set()
        for start in list(remaining):
            if start in removed:
                continue
            path = []
            seen_pos = {}
            cur = start
            while cur not in seen_pos and cur not in removed:
                seen_pos[cur] = len(path)
                path.append(cur)
                cur = top[cur]
            if cur in seen_pos:  # found a cycle
                for i in path[seen_pos[cur]:]:
                    sigma[i] = top[i]
                    removed.add(i)
        remaining -= removed
    return tuple(sigma), rounds


def random_market(n: int, rng: random.Random) -> list[list[int]]:
    return [rng.sample(range(n), n) for _ in range(n)]


def all_markets(n: int) -> Iterable[tuple[tuple[int, ...], ...]]:
    """Every market on n agents (only feasible for n <= 3)."""
    perms = list(itertools.permutations(range(n)))
    return itertools.product(perms, repeat=n)
