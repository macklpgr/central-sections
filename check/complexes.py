"""Exact tests for complexes with a free involution (Sections 3 to 5).

    python3 -I -B complexes.py

The complexes K come from three sources:
  - images of centrally symmetric triangulated spheres under random equivariant
    simplicial maps (antipodal pairs of vertices are identified as long as no
    simplex gets two opposite vertices),
  - such images after random orbits of top simplices are removed and added,
  - orientable surfaces of genus 2 with a free involution whose quotient has Euler
    characteristic -1. Here omega^2 is not zero, but there is no equivariant map
    from the 2-sphere.
A linear algebra computation finds a (d-1)-cycle on K/iota on which omega^(d-1)
is one, or shows that there is none. In the first case the program checks
  - Theorem 4, and the parity of Lemma 6 for random signs of all simplices,
  - formula (8) for the polynomials b_I, over the field with 1024 elements,
  - that the u_I with |I| = j are linearly independent (from Proposition 7),
  - the inequality of Proposition 8 for random labels, coefficientwise in t.
"""
from itertools import combinations
from math import comb
import random

rnd = random.Random(28122026)


def need(ok, what):
    if not ok:
        raise AssertionError(what)


# ------------------------------------------------------------- field, 2^10 elements
EXP, LOG = [1] * 2046, [0] * 1024
for i in range(1, 1023):
    x = EXP[i - 1] << 1
    EXP[i] = x ^ 0b10000001001 if x >> 10 else x
for i in range(1023):
    LOG[EXP[i]] = i
    EXP[i + 1023] = EXP[i]


def mul(a, b):
    return EXP[LOG[a] + LOG[b]] if a and b else 0


def inv(a):
    return EXP[(1023 - LOG[a]) % 1023]


def power(a, n):
    r = 1
    for _ in range(n):
        r = mul(r, a)
    return r


def det(m):
    m, r = [list(x) for x in m], 1
    for j in range(len(m)):
        i = next((i for i in range(j, len(m)) if m[i][j]), None)
        if i is None:
            return 0
        m[i], m[j] = m[j], m[i]
        r = mul(r, m[j][j])
        c = inv(m[j][j])
        for i in range(j + 1, len(m)):
            q = mul(m[i][j], c)
            if q:
                m[i] = [x ^ mul(q, y) for x, y in zip(m[i], m[j])]
    return r


def field_rank(m):
    m, r = [list(x) for x in m], 0
    for j in range(len(m[0]) if m else 0):
        i = next((i for i in range(r, len(m)) if m[i][j]), None)
        if i is None:
            continue
        m[i], m[r] = m[r], m[i]
        c = inv(m[r][j])
        for i in range(r + 1, len(m)):
            q = mul(m[i][j], c)
            if q:
                m[i] = [x ^ mul(q, y) for x, y in zip(m[i], m[r])]
        r += 1
    return r


# ------------------------------------------------------------- complexes; -v is opposite v
def closure(tops):
    return {frozenset(c) for F in tops for r in range(1, len(F) + 1)
            for c in combinations(sorted(F), r)}


def opposite(F):
    return frozenset(-v for v in F)


def cross_polytope(d):
    tops = [frozenset()]
    for i in range(1, d + 1):
        tops = [F | {s * i} for F in tops for s in (1, -1)]
    return set(tops)


def stellar(tops, F, new):
    """Subdivide F and -F, with new vertices new and -new."""
    for G, v in ((F, new), (opposite(F), -new)):
        out = set()
        for T in tops:
            if G <= T:
                out |= {(T - {w}) | {v} for w in G}
            else:
                out.add(T)
        tops = out
    return tops


def sphere(d, extra):
    tops = cross_polytope(d)
    for i in range(extra):
        faces = [F for F in closure(tops) if len(F) > 1]
        tops = stellar(tops, rnd.choice(sorted(faces, key=sorted)), d + 1 + i)
    return tops


def fold(tops):
    """Random equivariant simplicial image with free involution."""
    n = max(max(map(abs, F)) for F in tops)
    g = {v: v for i in range(1, n + 1) for v in (i, -i)}
    for _ in range(rnd.randint(0, 3 * n) if n > 1 else 0):
        a, b = rnd.sample(range(1, n + 1), 2)
        b *= rnd.choice((1, -1))
        h = {v: (b if w == a else -b if w == -a else w) for v, w in g.items()}
        if all(not any(-h[v] in {h[w] for w in F} for v in F) for F in tops):
            g = h
    return g


def random_signs(K):
    sign = {}
    for F in sorted(K, key=lambda F: (len(F), sorted(F))):
        if F not in sign:
            sign[F] = rnd.randint(0, 1)
            sign[opposite(F)] = 1 - sign[F]
    a = {}
    for F in sorted(K, key=len):
        a[F] = 1 if len(F) == 1 else sum(
            a[F - {v}] for v in F if sign[F - {v}] != sign[F]) % 2
    return sign, a


def orbit(F):
    return frozenset(min(sorted(F), sorted(opposite(F))))


def good_cycle(K, d):
    """A cycle z = iota z of K/iota with omega^(d-1)(z) = 1, or None."""
    tops = sorted({orbit(F) for F in K if len(F) == d}, key=sorted)
    if d == 1:
        z = {tops[0]: 1, opposite(tops[0]): 1}
        return z
    ridges = {H: i for i, H in enumerate(
        sorted({orbit(F) for F in K if len(F) == d - 1}, key=sorted))}
    sign, a = random_signs(K)
    basis = {}                                         # leading ridge -> (boundary, chain)
    for i, F in enumerate(tops):
        row, chain = 0, 1 << i
        for w in F:
            row ^= 1 << ridges[orbit(F - {w})]
        while row:
            h = row.bit_length()
            if h not in basis:
                basis[h] = (row, chain)
                break
            row, chain = row ^ basis[h][0], chain ^ basis[h][1]
        if not row:                                    # chain is a cycle
            cyc = [G for j, G in enumerate(tops) if chain >> j & 1]
            if sum(a[G] for G in cyc) % 2:             # one flag per orbit
                z = {}
                for G in cyc:
                    z[G] = z[opposite(G)] = 1
                return z
    return None


def test(d, K, z):
    f = [sum(len(F) == j for F in K) for j in range(1, d + 1)]
    need(all(x >= 2 ** j * comb(d, j) for j, x in enumerate(f, 1)), ("Theorem 4", f))

    sign, a = random_signs(K)
    need(sum(z.get(F, 0) * sign[F] * a[F] for F in K if len(F) == d) % 2 == 1,
         "Lemma 6")

    # polynomials: monomials are sorted tuples of vertices with repetition
    verts = sorted({v for F in K for v in F}, key=lambda v: (abs(v), v))
    par = dict(zip(sorted({abs(v) for v in verts}), rnd.sample(range(1, 1024), 400)))
    p = {v: [power(par[abs(v)], i) for i in range(d)] for v in verts}
    u, b = {(): {(): 1}}, {}
    for j in range(1, d + 1):
        for I in combinations(range(d), j):
            out = {}
            for i in I:
                for m, c in u[tuple(x for x in I if x != i)].items():
                    for v in verts:
                        if frozenset(m) | {v} in K:
                            n = tuple(sorted(m + (v,)))
                            out[n] = out.get(n, 0) ^ mul(c, p[v][i])
            b[I] = {m: c for m, c in out.items() if c}
            want = {tuple(sorted(F)): det([[p[v][i] for v in sorted(F)] for i in I])
                    for F in K if len(F) == j and a[F]}
            need(b[I] == {m: c for m, c in want.items() if c}, "formula (8)")
            u[I] = {m: c for m, c in b[I].items() if sign[frozenset(m)]}
        rows = [u[I] for I in combinations(range(d), j)]
        mons = sorted(set().union(*rows))
        need(field_rank([[r.get(m, 0) for m in mons] for r in rows]) == comb(d, j),
             "independence")

    # Proposition 8: labels in Z^k, opposite on opposite vertices
    for k in range(0, min(d, 3)):
        lab = {}
        for i in {abs(v) for v in verts}:
            x = tuple(rnd.randint(-2, 2) for _ in range(k))
            lab[i], lab[-i] = x, tuple(-c for c in x)
        meet = [0] * (d + 1)
        for F in K:
            meet[len(F)] += hull_has_zero([lab[v] for v in F], k)
        low = [2 * comb(d, s) * sum(comb(s - 1, i) for i in range(k, s))
               if s > k else 0 for s in range(d + 1)]
        for n in range(1, 3 * d + 1):
            c = [comb(n - 1, s - 1) if s else 0 for s in range(d + 1)]
            need(sum(x * y for x, y in zip(c, meet))
                 >= sum(x * y for x, y in zip(c, low)), "Proposition 8")
    return f


def hull_has_zero(pts, k):
    """Is 0 in conv(pts), for points in Z^k with k <= 2?"""
    if k == 0 or any(not any(p) for p in pts):
        return True
    if k == 1:
        return min(pts)[0] < 0 < max(pts)[0]
    # some open half-plane {x : a.x > 0} contains all points iff 0 is outside;
    # its boundary can be rotated until it is just past one of the points
    for q in pts:
        for s in (1, -1):
            a = (-s * q[1], s * q[0])                  # orthogonal to q
            v = [a[0] * x + a[1] * y for x, y in pts]
            w = [q[0] * x + q[1] * y for x, y in pts]
            if all(x > 0 or (x == 0 and y > 0) for x, y in zip(v, w)):
                return False
    return True


def barycentric(tops):
    """Barycentric subdivision of a pure 2-complex; opposite simplices keep signs."""
    name = {}
    for F in sorted(closure(tops), key=lambda F: (len(F), sorted(F))):
        if F not in name:
            name[F] = len(name) // 2 + 1
            name[opposite(F)] = -name[F]
    return {frozenset((name[frozenset((x,))], name[frozenset((x, y))], name[T]))
            for T in tops for x in T for y in T if x != y}


def surface():
    """Genus 2: two opposite handles on a subdivided octahedron."""
    tops = barycentric(barycentric(cross_polytope(3)))
    while True:
        F, G = rnd.sample(sorted(tops, key=sorted), 2)
        if len(F | G | opposite(F) | opposite(G)) < 12:
            continue
        g = {v: v for T in tops for v in T}
        for v, w in zip(rnd.sample(sorted(G), 3), sorted(F)):
            g[v], g[-v] = w, -w
        rest = [T for T in tops if T not in (F, G, opposite(F), opposite(G))]
        new = {frozenset(g[v] for v in T) for T in rest}
        if len(new) < len(rest) or any(len(T) < 3 for T in new):
            continue
        K = closure(new)
        if any(v in F and -v in F for F in K for v in F):
            continue
        edges = [E for E in K if len(E) == 2]
        if any(sum(E < T for T in new) != 2 for E in edges):
            continue
        verts = [v for (v,) in map(tuple, (F for F in K if len(F) == 1))]
        if len(verts) - len(edges) + len(new) != -2:
            continue
        ok = True                                      # links of vertices are circles
        for v in verts:
            link = [T - {v} for T in new if v in T]
            part = set(link.pop())
            while any(part & E for E in link):
                E = next(E for E in link if part & E)
                part |= E
                link.remove(E)
            ok &= not link
        if ok:
            return K, {T: 1 for T in new}


def main():
    count = dict(images=0, altered=0, no_class=0, surfaces=0, with_2d_vertices=0,
                 not_pure=0)
    for d, extra, times in ((1, 0, 5), (2, 1, 100), (2, 4, 200), (3, 2, 300),
                            (3, 5, 500), (3, 9, 200), (4, 3, 150), (4, 6, 150),
                            (5, 3, 20)):
        for t in range(times):
            tops = sphere(d, extra)
            g = fold(tops)
            z = {}
            for F in tops:
                G = frozenset(g[v] for v in F)
                if len(G) == d:
                    z[G] = z.get(G, 0) ^ 1
            K = closure({frozenset(g[v] for v in F) for F in tops})
            kind = "images"
            if t % 2 and d > 1:                        # remove and add top simplices
                kind = "altered"
                top = sorted((F for F in K if len(F) == d), key=sorted)
                for F in rnd.sample(top, min(len(top), rnd.randint(1, 3))):
                    K -= {F, opposite(F)}
                verts = sorted({abs(v) for F in K for v in F})
                for _ in range(rnd.randint(0, 6)):
                    F = frozenset(rnd.choice((1, -1)) * v for v in rnd.sample(verts, d))
                    K |= closure({F, opposite(F)})
                z = good_cycle(K, d)
                if z is None:
                    count["no_class"] += 1
                    continue
            else:
                need(good_cycle(K, d) is not None, "omega^(d-1) for an image")
            f = test(d, K, z)
            count[kind] += 1
            count["with_2d_vertices"] += f[0] == 2 * d
            count["not_pure"] += any(not any(F < G for G in K)
                                     for F in K if len(F) < d)
    for _ in range(20):
        K, z = surface()
        need(good_cycle(K, 3) is not None, "omega^2 for a surface")
        test(3, K, z)
        count["surfaces"] += 1
    print("Complexes with a free involution, d <= 5")
    for key, value in count.items():
        print(f"  {key:18s}{value}")
    need(min(count.values()) >= 5, "too few examples of some kind")
    print("PASS")


if __name__ == "__main__":
    main()
