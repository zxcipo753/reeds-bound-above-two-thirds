#!/usr/bin/env python3
"""Deterministic finite certificates for Reed's bound above two thirds of the order.

Python 3.8 or later. Graphs are tuples of adjacency bit masks. All optimization,
graph generation and rational arithmetic use the standard library.
"""

import json
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import NamedTemporaryFile

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "verification" / "summary.json"
pop = getattr(int, "bit_count", lambda mask: bin(mask).count("1"))


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def ceiling(numerator, denominator):
    return -(-numerator // denominator)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    adj = [0] * n
    for x, y in edges:
        if x == y:
            raise ValueError("loop in a simple graph")
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    return tuple(adj)


def cycle(n):
    return graph(n, ((i, (i + 1) % n) for i in range(n)))


def complement(g):
    full = (1 << len(g)) - 1
    return tuple(full ^ adj ^ (1 << i) for i, adj in enumerate(g))


def independent(g, mask):
    return all(not (g[v] & mask) for v in vertices(mask))


def triangle_free(g, mask):
    for v in vertices(mask):
        neighbors = g[v] & mask
        if any(g[w] & neighbors for w in vertices(neighbors)):
            return False
    return True


def components(g, mask):
    out = []
    while mask:
        frontier = mask & -mask
        part = frontier
        while frontier:
            seen = 0
            for v in vertices(frontier):
                seen |= g[v]
            frontier = seen & mask & ~part
            part |= frontier
        out.append(part)
        mask ^= part
    return out


def signatures(g):
    degrees = tuple(map(pop, g))
    return tuple(
        (degrees[v], tuple(sorted(degrees[w] for w in vertices(g[v])))) for v in range(len(g))
    )


def isomorphic(g, h, sig, target_sig):
    """Degree signatures only prune. A completed bijection checks every pair."""
    choices = [[j for j, token in enumerate(target_sig) if token == s] for s in sig]
    order = sorted(range(len(g)), key=lambda i: (len(choices[i]), -pop(g[i])))
    mapped = [-1] * len(g)

    def extend(k, used):
        if k == len(order):
            return True
        v = order[k]
        for j in choices[v]:
            if used & (1 << j):
                continue
            if all(((g[v] >> w) & 1) == ((h[j] >> mapped[w]) & 1) for w in order[:k]):
                mapped[v] = j
                if extend(k + 1, used | (1 << j)):
                    return True
        return False

    return extend(0, 0)


def extensions(previous, triangle_only=False):
    """Every graph arises by adding a vertex to a representative of its deletion."""
    buckets = defaultdict(list)
    result = []
    for h in previous:
        n = len(h)
        for neighborhood in range(1 << n):
            if triangle_only and not independent(h, neighborhood):
                continue
            g = tuple(row | (((neighborhood >> i) & 1) << n) for i, row in enumerate(h)) + (
                neighborhood,
            )
            sig = signatures(g)
            group = buckets[tuple(sorted(sig))]
            if any(isomorphic(g, other, sig, other_sig) for other, other_sig in group):
                continue
            group.append((g, sig))
            result.append(g)
    return result


class Tables:
    """Subset recurrences for independence, matching and both clique objectives."""

    def __init__(self, g):
        self.g = g
        n = len(g)
        self.full = (1 << n) - 1
        size = self.full + 1
        self.alpha = [0] * size
        self.nu = [0] * size
        self.cliques = [[] for _ in g]
        is_clique = [True] + [False] * self.full
        self.frame = [(0, 0)] * size  # maximize (surplus, minus class count)
        self.cover = [(0, 0)] * size  # minimize (class count, singleton count)
        self.cover_step = [0] * size
        for mask in range(1, size):
            bit = mask & -mask
            v = bit.bit_length() - 1
            rest = mask ^ bit
            self.alpha[mask] = max(self.alpha[rest], 1 + self.alpha[rest & ~g[v]])
            self.nu[mask] = max(
                [self.nu[rest]] + [1 + self.nu[rest ^ (1 << j)] for j in vertices(rest & g[v])]
            )
            if is_clique[rest] and not (rest & ~g[v]):
                is_clique[mask] = True
                self.cliques[v].append((mask, max(0, pop(mask) - 2), int(mask == bit)))
            best_frame = (-1, -size)
            best_cover = (size, size)
            for q, weight, single in self.cliques[v]:
                if q & mask != q:
                    continue
                left = mask ^ q
                w, neg = self.frame[left]
                best_frame = max(best_frame, (w + weight, neg - 1))
                c, u = self.cover[left]
                candidate = (c + 1, u + single)
                if candidate < best_cover:
                    best_cover = candidate
                    self.cover_step[mask] = q
            self.frame[mask] = best_frame
            self.cover[mask] = best_cover

    def frames(self, mask):
        if not mask:
            yield ()
            return
        v = (mask & -mask).bit_length() - 1
        w, neg = self.frame[mask]
        for q, weight, _ in self.cliques[v]:
            if q & mask == q and self.frame[mask ^ q] == (w - weight, neg + 1):
                for tail in self.frames(mask ^ q):
                    yield (q,) + tail

    def minimum_partition(self):
        mask = self.full
        result = []
        while mask:
            q = self.cover_step[mask]
            result.append(q)
            mask ^= q
        return result


def check_ends(tables, parts, stats):
    g, full = tables.g, tables.full
    large = [q for q in parts if pop(q) >= 3]
    residual = full ^ sum(large)
    singles = [q.bit_length() - 1 for q in parts if pop(q) == 1]
    a = tables.alpha[full]
    u = len(singles)
    w = sum(pop(q) - 2 for q in large)
    check(2 * len(parts) == len(g) - w + u, "partition identity")
    check(
        triangle_free(g, residual) and 2 * tables.nu[residual] + u == pop(residual),
        "triangle-free maximum-matching remainder",
    )
    ownership_check(g, parts, singles, a, stats)
    for cutoff in {3, max(3, w + 2)}:
        release_check(g, large, residual, a, cutoff)
        stats["small_release_checks"] += 1


def ownership_check(g, parts, singles, a, stats):
    u = len(singles)
    owners = defaultdict(set)
    for x in singles:
        lonely = 0
        for q in parts:
            if q == 1 << x:
                continue
            hits = q & ~g[x]
            check(hits != 0, "singleton sees each other color class")
            if pop(hits) == 1:
                lonely += 1
                if pop(q) >= 2:
                    owners[hits.bit_length() - 1].add(x)
        deg_c = len(g) - 1 - pop(g[x])
        check(lonely >= 2 * (len(parts) - 1) - deg_c, "lonely degree count")
    for y in owners:
        check(all(not (g[y] & (1 << x)) for x in singles), "swap with one singleton")
    for y, z in combinations(owners, 2):
        if len(owners[y] | owners[z]) >= 2:
            check(not (g[y] & (1 << z)), "swap with two distinct owners")
    if u >= 2:
        stats["partitions_with_multiple_singletons"] += 1
        stats["partitions_with_shared_ends"] += any(len(group) > 1 for group in owners.values())
    if u and all(sum(x in group for group in owners.values()) >= a - u + 2 for x in singles):
        stats["singleton_count_hypotheses_with_exposed_vertices"] += 1
        shared = sum(len(group) > 1 for group in owners.values())
        private = [sum(group == {x} for group in owners.values()) for x in singles]
        check(shared <= a - 2 * u and min(private) >= u + 2, "shared and private end counts")
        stats["certified_private_ends"] += sum(private)
        check(u * (u + 2) <= len(g) - u, "singleton square bound")


def release_check(g, large, residual, a, cutoff):
    full = (1 << len(g)) - 1
    threshold = a + 6 * cutoff + 3
    U, Z, B = residual, 0, 0
    w = loss = long_count = 0
    marked_groups = []
    for q in large:
        weight = pop(q) - 2
        w += weight
        if pop(q) > cutoff:
            long_count += 1
            Z |= q
            continue
        marked = sum(1 << v for v in vertices(q) if pop(g[v] & residual) > threshold)
        gap = weight - pop(marked)
        check(gap >= 0, "marked-vertex cap")
        loss += gap
        Z |= marked
        if gap:
            B |= q ^ marked
        else:
            U |= q ^ marked
            marked_groups.append(marked)
    check((U | Z | B) == full and pop(U) + pop(Z) + pop(B) == len(g), "release partition")
    check(triangle_free(g, U), "released induced graph")
    check(pop(Z) == w - loss + 2 * long_count and pop(B) <= 3 * loss, "release sizes")
    e = sum(pop(g[v] & residual) for v in vertices(B))
    check(e <= 3 * loss * threshold, "release edge cap")
    if residual:
        r = pop(residual)
        # This observed row minimum also validates (4) for every smaller h.
        h = min(pop(g[v] & (Z | B)) for v in vertices(residual))
        check(
            (h - w - 2 * long_count) * r + loss * (r - 3 * threshold) <= 0, "release inequality (4)"
        )
    return marked_groups


def minimum_singletons(t, stats):
    g, full = t.g, t.full
    parts = t.minimum_partition()
    u = t.cover[full][1]
    check(sum(pop(q) == 1 for q in parts) == u, "minimum singleton optimum")
    if not u:
        return
    a = t.alpha[full]
    check(min(map(pop, g)) <= a - u + 1, "minimum-singleton degree bound")
    big = sum(q for q in parts if pop(q) >= 3)
    R = full ^ big
    D = sum(1 << v for v in vertices(R) if t.nu[R ^ (1 << v)] == t.nu[R])
    neighbors = 0
    for v in vertices(D):
        check(not (g[v] & big), "exposable vertex and removed clique")
        neighbors |= g[v]
    S = neighbors & R & ~D
    pieces = components(g, D)
    check(len(pieces) == pop(S) + u, "Gallai-Edmonds component count")
    for q in pieces:
        check(
            all(2 * t.nu[q ^ (1 << v)] == pop(q) - 1 for v in vertices(q)),
            "factor-critical component",
        )
        check(2 * t.cover[q][0] == pop(q) + 1, "optimal restriction to exposed component")
        check(min(pop(g[v] & q) for v in vertices(q)) <= t.alpha[q], "odd component degree")
    stats["graphs_with_forced_singletons"] += 1


def tutte_check(g, nu, a, stats):
    n = len(g)
    full = (1 << n) - 1
    deficiency = n - 2 * nu
    best = -n
    d = min(map(pop, g))
    for S in range(1 << n):
        comps = components(g, full ^ S)
        s = pop(S)
        k = sum(pop(q) % 2 for q in comps)
        best = max(best, k - s)
        if k - s != deficiency or deficiency < 2:
            continue
        b = sum(pop(q) == 1 for q in comps)
        N_y = n - s - b
        check(k <= a and a >= 2 * (d - s) and 2 * k - b <= a, "independent neighborhoods")
        check(k * max(1, d - s + 1) <= n, "smallest odd component")
        check(N_y * max(0, d - a + b) <= s * a - b * d, "matching cut inequality")
        stats["deficient_tutte_witnesses"] += 1
    check(best == deficiency, "Tutte-Berge versus maximum matching")


def finite_graphs():
    stats = dict.fromkeys(
        (
            "graphs",
            "frames",
            "partitions_with_multiple_singletons",
            "partitions_with_shared_ends",
            "small_release_checks",
            "singleton_count_hypotheses_with_exposed_vertices",
            "certified_private_ends",
            "graphs_with_forced_singletons",
            "deficient_tutte_witnesses",
            "k4_free_graphs",
        ),
        0,
    )
    all_counts, triangle_counts = [], []
    layer = [()]
    for n in range(1, 8):
        layer = extensions(layer)
        all_counts.append(len(layer))
        triangles_absent = []
        for g in layer:
            t = Tables(g)
            check(
                t.cover[t.full][0] <= ceiling(n - min(map(pop, g)) + t.alpha[t.full], 2),
                "actual rounded Reed palette",
            )
            stats["graphs"] += 1
            stats["k4_free_graphs"] += not any(
                pop(q) >= 4 for group in t.cliques for q, _, _ in group
            )
            for parts in t.frames(t.full):
                check_ends(t, parts, stats)
                stats["frames"] += 1
            minimum_singletons(t, stats)
            if triangle_free(g, t.full):
                triangles_absent.append(g)
                tutte_check(g, t.nu[t.full], t.alpha[t.full], stats)
        triangle_counts.append(len(triangles_absent))
    final_layer = extensions(triangles_absent, triangle_only=True)
    for g in final_layer:
        t = Tables(g)
        tutte_check(g, t.nu[t.full], t.alpha[t.full], stats)
    triangle_counts.append(len(final_layer))
    check(all_counts == [1, 2, 4, 11, 34, 156, 1044], "unlabeled graph counts")
    check(triangle_counts == [1, 2, 3, 7, 14, 38, 107, 410], "triangle-free graph counts")
    stats.update(all_orders_1_to_7=all_counts, triangle_free_orders_1_to_8=triangle_counts)
    return stats


def all_order_grid():
    counts = dict.fromkeys(
        (
            "triples",
            "degree_hypothesis",
            "high_order_branch",
            "packing_branch",
            "degree_with_failed_packing_criterion",
            "high_clique_overlap",
            "packing_equality",
        ),
        0,
    )
    for n in range(1, 129):
        for delta in range(n):
            for omega in range(1, delta + 2):
                K = ceiling(delta + omega + 1, 2)
                packing = 7 * K >= 3 * n + 4 * omega - 3
                counts["triples"] += 1
                counts["packing_equality"] += 7 * K == 3 * n + 4 * omega - 3
                if 8 * delta < 7 * n:
                    continue
                counts["degree_hypothesis"] += 1
                counts["degree_with_failed_packing_criterion"] += not packing
                if 8 * omega > n + 104:
                    check(delta + omega >= n - 1, "high-clique overlap")
                    counts["high_clique_overlap"] += 1
                if delta + omega >= n - 1:
                    check(2 * (K + 1) >= n + 1, "Rabern branch")
                    counts["high_order_branch"] += 1
                else:
                    check(7 * delta - omega >= 6 * n + 2 and packing, "all-order packing branch")
                    counts["packing_branch"] += 1
    witnesses = []
    for j in (3, 4, 8, 12, 20, 32):
        L, z = j**6, j**4
        m, a, h, K = 8 * L, L + j**5, 4, 4 * L - 2
        delta, u = 2 * K - a - 1, a - z
        t, D = u + 2, m - 1 - K
        Y = m - 3 * t - u
        check(K == ceiling(delta + a + 1, 2) and h == m - 2 * K, "witness rounding")
        check(t == h + u - 2 and (m - 3 * t - u) % 2 == 0, "witness parity")
        check(0 < Y < D and (t + 2) * Y <= t * (Y + 2 * z + 4), "witness capacity")
        check(t + 2 == m - 1 - delta - z and 8 * delta < 7 * m, "witness row degree")
        witnesses.append({"j": j, "n": m, "delta": delta, "omega": a, "residual_Y": Y})
    check(counts["degree_with_failed_packing_criterion"] > 0, "both degree branches exercised")
    return {"order_grid": [1, 128], "counts": counts, "scalar_witnesses": witnesses}


def quantitative_margins():
    """Universal rational margins after sigma >= 300*m**(5/6) and sigma <= m."""
    root_ratio = Fraction(1, 300**3)
    inverse_sigma = Fraction(1, 300**6)
    packed_fraction = Fraction(1, 100000)
    margins = {
        "first_release_coefficient_minus_half_sigma": Fraction(1, 2)
        - 21 * root_ratio
        - 9 * inverse_sigma,
        "packed_fraction_minus_three_w_over_m": packed_fraction - 3 * 85 * root_ratio,
        "small_a_branch_m_minus_7h_minus_8a_over_m": Fraction(1, 2) - 7 * 84 * root_ratio,
        "large_a_branch_residual_order_over_a_minus_five_halves": 3 * (1 - packed_fraction)
        - Fraction(5, 2),
        "large_a_branch_min_degree_over_a_minus_99_percent": Fraction(1, 100)
        - 16 * packed_fraction,
        "second_release_coefficient_over_sigma": 1 - 21 * 85 * root_ratio - 63 * inverse_sigma,
        "matching_edge_lower_minus_upper_over_a_squared": Fraction(475, 1000)
        - (1 - Fraction(96 * 99, 10000)),
    }
    check(
        all(value > 0 for value in margins.values()), "strict rational margins in the degree proof"
    )
    # With target degree equal to or above threshold, ambient and core orders
    # may differ, as may the ambient clique number and that of the core.
    rows = 0
    for y in (320, 401, 512, 1000):
        n = y**6
        threshold = ceiling(2 * n, 3) + 100 * y**5
        for m in {n, n - 1, (threshold + n) // 2, threshold + 4}:
            for delta in {threshold, threshold + 1, (threshold + m) // 2}:
                for omega in {2, 3, max(2, (m - delta) // 3)}:
                    K = ceiling(delta + omega + 1, 2)
                    h = m - 2 * K
                    if h < 2:
                        continue
                    for a in {1, 2, omega}:
                        sigma = m - 3 * (h + a)
                        check(
                            m - 1 - delta >= h + omega >= h + a,
                            "original maximum degree on the core",
                        )
                        check(
                            sigma >= 3 * delta - 2 * m + 3 and sigma**6 >= 300**6 * m**5,
                            "ambient density and core sixth-power certificate",
                        )
                        rows += 1
    check(rows > 0, "ambient and core rows")
    return {
        "lower_margins": {key: str(value) for key, value in margins.items()},
        "ambient_and_core_rows": rows,
    }


def quantitative_grid():
    # m=y^6 keeps every root exact. Select both sides of a=m/16,
    # integer parity of h, and values at and adjoining the release boundary.
    counts = dict.fromkeys(
        (
            "cores",
            "first_release_rows",
            "small_a",
            "large_a",
            "second_release_rows",
            "parity_even",
            "parity_odd",
        ),
        0,
    )
    a_values = set()
    for y in list(range(301, 650, 7)) + [1000, 2048, 4096]:
        m, x = y**6, y**3
        for goal in [300 * y**5, m // 3, m // 2, 13 * m // 16, 7 * m // 8, m - 18]:
            budget = (m - goal) // 3
            sigma = m - 3 * budget
            if sigma < 300 * y**5:
                continue
            cap = 84 * m * m * x // (sigma * sigma)
            choices = {2, 3, cap, cap // 2, budget - 1, budget - 2}
            choices.update(budget - (m // 16 + i) for i in (-1, 0, 1))
            for h in sorted(choices):
                a = budget - h
                if h < 2 or h > cap or a < 1 or (m - h) % 2:
                    continue
                counts["cores"] += 1
                a_values.add(a)
                K = (m - h) // 2
                for offset in (0, 1):
                    delta = 2 * K - a - 1 - offset
                    check(
                        ceiling(delta + a + 1, 2) == K and m - 1 - delta == h + a + offset,
                        "core palette and both numerator parities",
                    )
                    check(sigma >= 3 * delta - 2 * m + 3, "sigma offset")
                    counts["parity_even" if offset == 0 else "parity_odd"] += 1
                check(x * 300**3 <= sigma and 300**3 * h <= 84 * sigma, "root and h estimates")
                if 16 * a <= m:
                    check(7 * K >= 3 * m + 4 * a - 3, "small independence branch")
                    counts["small_a"] += 1
                else:
                    check(a >= 4000 and 3 * a <= m, "matching input range")
                    counts["large_a"] += 1
                for u in (0, 1, x - 2):
                    for w in {0, max(0, h - 2), h + u - 2}:
                        check(300**3 * w <= 85 * sigma and 300000 * w < m, "packed order")
                        r = m - 3 * w
                        coefficient = r - 3 * (a + 6 * x + 3)
                        check(2 * coefficient >= sigma, "first release coefficient")
                        for ell in {0, min(x, w // (x - 1))}:
                            rhs = (w + 2 * ell - h) * r
                            loss = rhs // coefficient
                            check(
                                loss * coefficient <= rhs < (loss + 1) * coefficient,
                                "integer release boundary",
                            )
                            if loss >= 0:
                                check(loss * sigma <= 6 * m * x, "loss from (4)")
                            counts["first_release_rows"] += 1
                        if 16 * a > m:
                            check(
                                2 * r >= 5 * a and r <= 16 * a and 100 * (a - 3 * w) >= 99 * a,
                                "matching branch uses actual remainder",
                            )
                        if u <= 1:
                            M = max(3, w + 2)
                            check(
                                w < h and r - 3 * (a + 6 * M + 3) > 0,
                                "second release has positive left side including zero loss",
                            )
                            counts["second_release_rows"] += 1
    check(2 in a_values and all(counts.values()), "quantitative grid coverage")
    return {
        "A": 100,
        "n_star": 1,
        "matching_a_min": 4000,
        "first_loss_constant": 6,
        "height_constant": 84,
        "packed_weight_constant": 85,
        "counts": counts,
        "rational_certificate": quantitative_margins(),
    }


def targeted_ownership():
    # Three Clebsch graphs give 48 neighbors of an exposed vertex. Certify
    # alpha <= 23 by adding their independent-set bounds to eight triangles.
    clebsch = tuple(sum(1 << (v ^ step) for step in (1, 2, 4, 8, 15)) for v in range(16))
    check(triangle_free(clebsch, 65535), "Clebsch triangle bound")
    alpha = max(pop(mask) for mask in range(65536) if independent(clebsch, mask))
    check(alpha == 5, "Clebsch independence certificate")
    edges = []
    for block in range(3):
        edges.extend(
            (16 * block + i, 16 * block + j)
            for i in range(16)
            for j in vertices(clebsch[i])
            if i < j
        )
    for v in range(48):
        edges.extend([(72, v), (48 + v // 2, v)])
    for i in range(48, 72, 3):
        edges.extend(combinations(range(i, i + 3), 2))
    g = graph(73, edges)
    full = (1 << 73) - 1
    check(all(triangle_free(g, g[v]) for v in range(73)), "ownership host is K4-free")
    check(
        g[72] == (1 << 48) - 1, "an independent set using the singleton avoids all Clebsch blocks"
    )
    parts = [((3 << (2 * i)) | (1 << (48 + i))) for i in range(24)] + [1 << 72]
    check(
        sum(parts) == full
        and all(all(pop(g[v] & q) == pop(q) - 1 for v in vertices(q)) for q in parts),
        "maximum 24 triangles on 73 vertices",
    )
    stats = defaultdict(int)
    ownership_check(g, parts, [72], 3 * alpha + 8, stats)
    check(
        stats["singleton_count_hypotheses_with_exposed_vertices"] == 1,
        "nonvacuous local private-end bound",
    )
    return {
        "order": 73,
        "triangles": 24,
        "exposed_vertices": 1,
        "independence_upper": 23,
        "private_ends": stats["certified_private_ends"],
    }


def targeted_releases():
    records = []
    for active in ((), (0,), (0, 1), (0, 1, 2), (0, 1, 2, 3)):
        n_r = 120
        residual = (1 << n_r) - 1
        edges = [(i, (i + 1) % n_r) for i in range(n_r)]
        groups, centers = [], 0
        start = n_r
        for i, size in enumerate((3, 4, 3, 3)):
            cell = range(start, start + size)
            groups.append(sum(1 << v for v in cell))
            edges.extend(combinations(cell, 2))
            for z in range(start, start + size - 2):
                centers |= 1 << z
                if i in active:
                    edges.extend((z, j) for j in range(n_r))
            start += size
        g = graph(start, edges)
        # Removing the centers leaves a triangle-free graph, hence every
        # packing has weight at most their number. The specified cells attain it.
        check(triangle_free(g, ((1 << start) - 1) ^ centers), "upper certificate on surplus")
        a = n_r // 2 + len(groups)
        sample = sum(1 << v for v in range(0, n_r, 2))
        sample |= sum(1 << max(vertices(q)) for q in groups)
        check(independent(g, sample) and pop(sample) == a, "exact independence certificate")
        exchanges = 0
        for M in (3, 4, 5):
            marked = release_check(g, groups, residual, a, M)
            for length in range(1, min(3, len(marked)) + 1):
                for chosen in combinations(marked, length):
                    used = {0, 1, 2}
                    for z in vertices(sum(chosen)):
                        edge = next(
                            (v, (v + 1) % n_r)
                            for v in range(n_r)
                            if v not in used
                            and (v + 1) % n_r not in used
                            and g[z] & (1 << v)
                            and g[z] & (1 << ((v + 1) % n_r))
                        )
                        used.update(edge)
                    exchanges += 1
        records.append({"active_cells": list(active), "simultaneous_exchanges": exchanges})
    return records


def packing_scores(g):
    n = len(g)
    full = (1 << n) - 1
    big = []
    for size in (3, 4):
        for cell in combinations(range(n), size):
            q = sum(1 << v for v in cell)
            if all(pop(g[v] & q) == size - 1 for v in cell):
                big.append((q, size))

    @lru_cache(None)
    def nu(mask):
        if not mask:
            return 0
        bit = mask & -mask
        rest = mask ^ bit
        return max(
            [nu(rest)] + [1 + nu(rest ^ (1 << v)) for v in vertices(rest & g[bit.bit_length() - 1])]
        )

    scores = {}

    def visit(i, mask, fours, triples):
        key = (fours, triples)
        scores[key] = min(scores.get(key, n + 1), pop(mask) - 2 * nu(mask))
        for j in range(i, len(big)):
            q, size = big[j]
            if q & mask == q:
                visit(j + 1, mask ^ q, fours + (size == 4), triples + (size == 3))

    visit(0, full, 0, 0)
    return scores


def matching_examples():
    for size in (3, 4):
        edges = list(combinations(range(size), 2)) + [(v, size + v) for v in range(size)]
        scores = packing_scores(graph(2 * size, edges))
        check(
            scores[0, 0] == 0 and scores[int(size == 4), int(size == 3)] == size,
            "private-leaf matching deficiency",
        )
    paths = []
    for j in (0, 1, 2, 4, 6):
        edges = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]
        path = [2] + list(range(6, 6 + 2 * j)) + [3]
        scores = packing_scores(graph(6 + 2 * j, edges + list(zip(path, path[1:]))))
        check(scores == {(0, 0): 0, (0, 1): 1, (0, 2): 0}, "two terminal triangles")
        paths.append({"internal_vertices": 2 * j, "deficiency_by_triangle_count": [0, 1, 0]})
    balanced = []
    for t in (2000, 2001):
        n, a, half = 5 * t, 2 * t, t // 2
        edges = [(i * t + j, ((i + 1) % 5) * t + half + j) for i in range(5) for j in range(half)]
        if t % 2:
            edges.extend([(t - 1, 2 * t - 1), (3 * t - 1, 4 * t - 1)])
        used = {v for xy in edges for v in xy}
        check(
            len(used) == 2 * len(edges) and n - len(used) == n % 2, "explicit near-perfect matching"
        )
        check(all((x // t - y // t) % 5 in (1, 4) for x, y in edges), "blow-up matching adjacency")
        check(a >= 4000 and 5 * a <= 2 * n and n <= 16 * a, "finite matching lemma at scale")
        balanced.append(
            {"order": n, "independence": a, "min_degree": a, "unmatched": n - len(used)}
        )
    return {"private_leaf_sizes": [3, 4], "triangle_paths": paths, "cycle_blowups": balanced}


def cycle_palettes(p, demand):
    k = p // 2
    rounds, rem = divmod(demand, k)
    bags = [[] for _ in range(p)]
    for j in range(rounds):
        for shift in range(p):
            for i in range(k):
                bags[(shift + 2 * i) % p].append(j * p + shift)
    if rem:
        short = 2 * rem + 1
        walk = list(range(short)) + [0] + [1, 0] * (k - rem)
        check(len(walk) == p + 1 and walk[-1] == walk[0], "closed odd-cycle walk")
        for v in range(p):
            bags[v].extend(rounds * p + (walk[v] - 2 * i) % short for i in range(rem))
    expected = ceiling(p * demand, k)
    check(all(len(set(b)) == demand for b in bags), "odd-cycle demands")
    check(all(set(bags[i]).isdisjoint(bags[(i + 1) % p]) for i in range(p)), "adjacent palettes")
    check(len(set().union(*bags)) == expected, "capacity lower bound attained")
    return bags


@lru_cache(None)
def base_capacities(p):
    g = cycle(p)
    cg = complement(g)
    alpha = max(pop(mask) for mask in range(1 << p) if independent(g, mask))
    omega = max(pop(mask) for mask in range(1 << p) if independent(cg, mask))
    return alpha, omega


def fractional_orbit(g, p, t):
    """Translate a maximum stable set under position, copy and pentagon rotations."""
    k = p // 2
    coverage = [0] * len(g)
    for position, copy, label in product(range(p), range(t), range(5)):
        mask = 0
        for i in range(k):
            start = 5 * (((position + 2 * i) % p) * t + copy)
            for v in (start + label, start + (label + 2) % 5):
                mask |= 1 << v
                coverage[v] += 1
        check(pop(mask) == 2 * k and independent(g, mask), "fractional orbit stable set")
    check(set(coverage) == {2 * k}, "fractional orbit covers every vertex equally")
    return Fraction(len(g), 2 * k)


def pentagon_bags(p, t, edited=False):
    width = 5 * t
    bag = (1 << width) - 1
    g = []
    for i in range(p):
        neighbors = (bag << (width * ((i - 1) % p))) | (bag << (width * ((i + 1) % p)))
        for j in range(t):
            pos = i * width + 5 * j
            outside = neighbors | ((bag << (i * width)) ^ (31 << pos))
            for k in range(5):
                internal = {(k - 1) % 5, (k + 1) % 5}
                if edited and k in (0, 4):
                    internal.remove(4 - k)
                g.append(outside | sum(1 << (pos + v) for v in internal))
    return tuple(g)


def color_count(g, colors):
    groups = defaultdict(int)
    for v, c in enumerate(colors):
        if c is None:
            continue
        check(not (groups[c] & g[v]), "color collision")
        groups[c] |= 1 << v
    return len(groups)


def bag_colors(palettes, t, edited=False, delete_first=False):
    colors = []
    for i, bag in enumerate(palettes):
        pos = 0
        for j in range(t):
            if delete_first and i == j == 0:
                local = (None, 0, 1, 0, 1)
            else:
                local = (0, 1, 0, 1, 0) if edited else (0, 1, 0, 1, 2)
            colors.extend(None if v is None else bag[pos + v] for v in local)
            pos += 1 + max(v for v in local if v is not None)
        check(pos == len(bag), "pentagon bag palette consumption")
    return colors


def critical_family(p, t):
    k = p // 2
    g, edited = pentagon_bags(p, t), pentagon_bags(p, t, True)
    n = len(g)
    deg, omega, alpha = 15 * t - 3, 4 * t, 2 * k
    check(
        n == 5 * p * t and set(map(pop, g)) == {deg} and max(map(pop, edited)) == deg,
        "before/after maximum degree",
    )
    clique = sum(3 << (5 * (i * t + j)) for i in (0, 1) for j in range(t))
    stable = sum(5 << (10 * i * t) for i in range(k))
    for h in (g, edited):
        check(
            all((h[v] & clique) == (clique ^ (1 << v)) for v in vertices(clique)),
            "maximum clique lower certificate",
        )
    check(
        independent(g, stable) and pop(stable) == alpha and pop(clique) == omega,
        "independent and clique witnesses",
    )
    check(
        base_capacities(p) == (k, 2) and base_capacities(5) == (2, 2),
        "exact independent-set and clique capacities in outer and inner cycles",
    )
    chi = color_count(g, bag_colors(cycle_palettes(p, 3 * t), t))
    chi_after = color_count(edited, bag_colors(cycle_palettes(p, 2 * t), t, edited=True))
    check(chi == ceiling(3 * t * p, k) and chi_after == ceiling(2 * t * p, k), "integral optima")
    is_critical = (3 * t) % k == 1
    if is_critical:
        bags = cycle_palettes(p, 3 * t - 1)
        first = p * ((3 * t - 1) // k)
        for i in range(1, p):
            bags[i].append(first + i % 2)
        lowered = color_count(g, bag_colors(bags, t, delete_first=True))
        check(lowered == chi - 1, "representative vertex deletion in a transitive graph")
    else:
        check(ceiling(3 * t * p - 1, k) == chi, "unchanged lower bound after deletion")
    chi_f = fractional_orbit(g, p, t)
    check(chi_f == Fraction(n, alpha), "fractional capacity lower bound attained")
    gap = chi - chi_f
    if p == 15 and is_critical:
        check(gap == Fraction(n, 70) + Fraction(6, 7), "fifteen-cycle critical gap")
    if p == 5:
        check(gap == Fraction(n, 20) + Fraction(t % 2, 2), "five-cycle gap for both parities")
    changes = [pop(x ^ y) for x, y in zip(g, edited)]
    check(max(changes) == 1 and sum(changes) == 2 * p * t, "edits are a matching")
    K = ceiling(deg + omega + 1, 2)
    check(chi_after < chi < K, "both optima strictly below common Reed palette")
    return {
        "p": p,
        "t": t,
        "n": n,
        "delta": deg,
        "omega": omega,
        "alpha": alpha,
        "chi": chi,
        "chi_f": str(chi_f),
        "chi_minus_chi_f": str(gap),
        "vertex_critical": is_critical,
        "reed_palette": K,
        "edited_chi": chi_after,
        "chromatic_drop": chi - chi_after,
        "removed_edges": p * t,
        "normalized_cut_norm": str(Fraction(2 * p * t, n * n)),
    }


def seven_cycle_examples():
    records = []
    for b in range(1, 7):
        bags = cycle_palettes(7, b)
        complete = graph(b, combinations(range(b), 2))
        g = substitute(cycle(7), [complete] * 7)
        chi = color_count(g, [c for bag in bags for c in bag])
        check(
            set(map(pop, g)) == {3 * b - 1} and base_capacities(7) == (3, 2),
            "seven-cycle degree, independent-set and clique upper certificates",
        )
        stable = sum(1 << (i * b) for i in (0, 2, 4))
        clique = (1 << (2 * b)) - 1
        check(
            independent(g, stable)
            and all((g[v] & clique) == (clique ^ (1 << v)) for v in vertices(clique)),
            "seven-cycle witnesses",
        )
        K = ceiling(5 * b, 2)
        check(chi <= K and (chi == K) == (b in (1, 2, 4)), "seven-cycle Reed equalities")
        if b % 3 == 1:
            decreased = cycle_palettes(7, b - 1)
            start = 7 * ((b - 1) // 3)
            for i in range(1, 7):
                decreased[i].append(start + i % 2)
            check(
                len(decreased[0]) == b - 1
                and all(len(q) == b for q in decreased[1:])
                and all(set(decreased[i]).isdisjoint(decreased[(i + 1) % 7]) for i in range(7))
                and len(set().union(*decreased)) == chi - 1,
                "seven-cycle deletion coloring",
            )
            check(
                color_count(g, [None] + [c for bag in decreased for c in bag]) == chi - 1,
                "seven-cycle deletion coloring on individual vertices",
            )
        else:
            check(ceiling(7 * b - 1, 3) == chi, "seven-cycle deletion lower bound")
        records.append(
            {
                "b": b,
                "n": 7 * b,
                "delta": 3 * b - 1,
                "omega": 2 * b,
                "alpha": 3,
                "chi": chi,
                "K": K,
                "reed_equality": (chi == K),
                "vertex_critical": (b % 3 == 1),
            }
        )
    return records


def dense_pairs():
    records = []
    for m in (1, 2, 7, 16, 31, 64, 125):
        s = next(i for i in range(1, m + 1) if i**10 >= m**3)
        pairs = {(v, (v + shift) % m) for shift in range(s) for v in range(m)}
        check(len(pairs) == m * s and all((v, v) in pairs for v in range(m)), "missing matchings")
        for shift in range(s):
            check(len({(v + shift) % m for v in range(m)}) == m, "perfect translation matching")
        retained = [sum((v, (v + j) % m) not in pairs for v in range(m)) for j in range(m)]
        check(sum(retained) == m * (m - s) and max(retained) >= m - s, "present shift average")
        check(max(retained) == (m if s < m else 0), "cyclic present pair matching")
        isolated_rows = {(v, y) for v in range(s) for y in range(m)}
        diagonal = [(v, v) for v in range(m) if (v, v) not in isolated_rows]
        check(
            len(isolated_rows) == m * s and len(diagonal) == m - s, "sharp unmatched bound per side"
        )
        intervals = {(v + j) % m for v in range(0, m, s) for j in range(s)}
        check(len(intervals) == m and len(range(0, m, s)) == ceiling(m, s), "interval cover")
        order = 10 * m
        full = (1 << order) - 1
        rows = [full ^ (1 << v) for v in range(order)]
        for i, j in combinations(range(10), 2):
            for x, y in pairs:
                v, z = i * m + x, j * m + y
                rows[v] ^= 1 << z
                rows[z] ^= 1 << v
        check(set(map(pop, rows)) == {order - 1 - 9 * s}, "all ten-part degrees")
        check(color_count(rows, [v % m for v in range(order)]) == m, "label coloring")
        clique = (1 << m) - 1
        check(
            all((rows[v] & clique) == (clique ^ (1 << v)) for v in range(m)),
            "same-part clique lower certificate",
        )
        records.append(
            {
                "m": m,
                "missing_degree_per_pair": s,
                "missing_edges_per_pair": len(pairs),
                "cross_density": str(Fraction(m - s, m)),
                "minimum_interval_cover": ceiling(m, s),
                "missing_matching_deficiency": 0,
                "cyclic_present_matching_size": max(retained),
                "worst_unmatched_per_side_at_this_density": m - len(diagonal),
                "omega": m,
                "chi": m,
                "completed_clique": 10 * m,
            }
        )
    return records


def substitute(base, bags):
    start = 0
    blocks = []
    for g in bags:
        blocks.append(((1 << len(g)) - 1) << start)
        start += len(g)
    result = []
    for i, g in enumerate(bags):
        external = sum(blocks[j] for j in vertices(base[i]))
        lower = (blocks[i] & -blocks[i]).bit_length() - 1
        result.extend(external | (adj << lower) for adj in g)
    return tuple(result)


def graph_stats(g):
    t = Tables(complement(g))
    delta, omega, chi = max(map(pop, g)), t.alpha[t.full], t.cover[t.full][0]
    return delta, omega, chi


def rounding_and_cuts():
    single = (0,)
    edge = graph(2, [(0, 1)])
    empty = (0, 0)
    path3 = graph(3, [(0, 1), (1, 2)])
    substitutions = []
    for base, bags in [
        (edge, [cycle(5), path3]),
        (path3, [empty, path3, edge]),
        (cycle(5), [edge, single, empty, single, edge]),
        (single, [cycle(5)]),
    ]:

        def excess_twice(g):
            deg, omega, chi = graph_stats(g)
            return 2 * chi - deg - omega - 1

        value = excess_twice(substitute(base, bags))
        upper = 2 * len(bags) + max(map(excess_twice, bags))
        check(value <= upper, "substitution excess")
        substitutions.append({"bags": len(bags), "twice_excess": value, "twice_upper_bound": upper})
    cuts = []
    for k, local, cross in [
        (2, [[0, 1], [0, 1], [0, 1]], [(0, 2), (2, 4), (4, 0), (1, 5)]),
        (3, [[0, 1, 2], [0]], [(0, 3), (1, 3), (2, 3)]),
        (2, [[0, 1], [0, 1]], [(0, 2)]),
    ]:
        edges, start = list(cross), 0
        for palette in local:
            edges.extend(
                (start + x, start + y)
                for x, y in combinations(range(len(palette)), 2)
                if palette[x] != palette[y]
            )
            start += len(palette)
        g = graph(start, edges)
        total = trials = 0
        best, best_colors = len(cross) + 1, None
        maps = list(permutations(range(k)))
        for choices in product(maps, repeat=len(local)):
            colors = [p[v] for p, bag in zip(choices, local) for v in bag]
            cost = sum(colors[x] == colors[y] for x, y in cross)
            total += cost
            trials += 1
            if cost < best:
                best, best_colors = cost, colors
        check(total * k == trials * len(cross), "expected number of monochromatic edges")
        selected = {x for x, y in cross if best_colors[x] == best_colors[y]}
        for i, v in enumerate(sorted(selected)):
            best_colors[v] = k + i
        chi = graph_stats(g)[2]
        upper = k + len(cross) // k
        check(chi <= color_count(g, best_colors) <= upper, "sparse-cut repair")
        cuts.append(
            {
                "k": k,
                "crossing_edges": len(cross),
                "chi": chi,
                "bound": upper,
                "minimum_conflicts": best,
                "number_of_permutations": trials,
            }
        )
    return {"substitutions": substitutions, "cuts": cuts}


def main():
    all_order = all_order_grid()
    quantitative = quantitative_grid()
    small = finite_graphs()
    results = {
        "status": "PASS",
        "version": "1.0.0",
        "scope": "Exact finite computations and constructive certificates; the general theorems are proved analytically.",
        "quantitative_degree": quantitative,
        "all_order_degree": all_order,
        "finite_graphs": small,
        "private_end_certificate": targeted_ownership(),
        "release_examples": targeted_releases(),
        "matching_examples": matching_examples(),
        "pentagon_families": [
            critical_family(p, t)
            for p, ts in [(15, (1, 2, 3, 5, 12)), (5, (1, 2, 3, 4, 5))]
            for t in ts
        ],
        "seven_cycle_blowups": seven_cycle_examples(),
        "dense_pairs": dense_pairs(),
        "rounding_and_cuts": rounding_and_cuts(),
    }
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    # Validate before replacing the previous complete certificate.
    with NamedTemporaryFile("w", encoding="utf-8", dir=str(OUTPUT.parent), delete=False) as out:
        temporary = Path(out.name)
        try:
            json.dump(results, out, indent=2, sort_keys=True)
            out.write("\n")
        except BaseException:
            temporary.unlink()
            raise
    try:
        temporary.chmod(0o644)
        temporary.replace(OUTPUT)
    finally:
        if temporary.exists():
            temporary.unlink()
    print("PASS  quantitative degree bound: A=100, n_star=1")
    print("PASS  all-order degree grid: {} triples".format(all_order["counts"]["triples"]))
    print(
        "PASS  clique partitions: {} graphs, {} tied optima".format(
            small["graphs"], small["frames"]
        )
    )
    print(
        "PASS  matching: {} triangle-free graphs through order 8".format(
            sum(small["triangle_free_orders_1_to_8"])
        )
    )
    print("PASS  critical families, edge deletions, substitutions, dense pairs and sparse cuts")
    print("Wrote verification/summary.json")


if __name__ == "__main__":
    main()
