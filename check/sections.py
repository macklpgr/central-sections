"""Exact tests for sections of small simplicial polytopes.

    python3 -I -B sections.py

Integer and rational arithmetic only, standard library only.

For random centrally symmetric simplicial polytopes T and random central
subspaces L (generic ones, and ones through vertices or through points inside
faces) the program computes the face numbers of the section P = T n L from the
faces of T whose relative interior meets L, and compares them with
  - the face numbers of P computed a second time from its inequalities,
  - the bound of Theorem 1 and the simplicial image of Section 2,
  - the bound of Theorem 2 if the section is transverse,
  - the inequality of Theorem 3 if L meets the interior of every facet.
Theorem 9 (an involution with a fixed line) and the cube in the 5-simplex are
tested in the same way.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd
import random

rnd = random.Random(20261228)


def need(ok, what):
    if not ok:
        raise AssertionError(what)


# ---------------------------------------------------------------- linear algebra
def echelon(rows):
    """Reduced row echelon form over Q and the list of pivot columns."""
    rows = [list(map(Fraction, r)) for r in rows]
    piv = []
    if not rows:
        return rows, piv
    for j in range(len(rows[0])):
        p = len(piv)
        i = next((i for i in range(p, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[p], rows[i] = rows[i], rows[p]
        c = rows[p][j]
        rows[p] = [x / c for x in rows[p]]
        for i in range(len(rows)):
            if i != p and rows[i][j]:
                c = rows[i][j]
                rows[i] = [x - c * y for x, y in zip(rows[i], rows[p])]
        piv.append(j)
    return rows, piv


def rank(rows):
    return len(echelon(rows)[1])


def kernel(rows, n):
    """Basis of {x in Q^n : rows x = 0}, scaled to integers."""
    if not rows:
        return [[int(i == j) for j in range(n)] for i in range(n)]
    red, piv = echelon(rows)
    out = []
    for f in range(n):
        if f in piv:
            continue
        x = [Fraction(0)] * n
        x[f] = Fraction(1)
        for i, j in enumerate(piv):
            x[j] = -red[i][f]
        m = 1
        for c in x:
            m = m * c.denominator // gcd(m, c.denominator)
        out.append([int(c * m) for c in x])
    return out


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


# ---------------------------------------------------------------- polytopes
def facets(pts):
    """Facets of conv(pts), the origin inside: {vertex set: normal a}, a.x <= 1."""
    D, out, seen = len(pts[0]), {}, set()
    for S in combinations(range(len(pts)), D):
        if any(set(S) <= F for F in out):
            continue
        red, piv = echelon([list(pts[i]) + [1] for i in S])
        if piv != list(range(D)):
            continue
        a = [red[i][D] for i in range(D)]
        val = [dot(a, p) for p in pts]
        if max(val) <= 1:
            out[frozenset(i for i, v in enumerate(val) if v == 1)] = a
    return out


def boundary(fac):
    """All nonempty proper faces of a simplicial polytope."""
    return {frozenset(c) for F in fac for r in range(1, len(F) + 1)
            for c in combinations(sorted(F), r)}


def balanced(faces, lab, k):
    """Balanced simplices with their nullity, and the minimal ones."""
    minimal = []
    for A in faces:
        if len(A) > k + 1:
            continue
        idx = sorted(A)
        ker = kernel([list(r) for r in zip(*[lab[i] for i in idx])], len(idx))
        if len(ker) == 1 and (all(x > 0 for x in ker[0])
                              or all(x < 0 for x in ker[0])):
            minimal.append(A)
    out = {}
    for A in faces:
        inside = [C for C in minimal if C <= A]
        if inside and frozenset().union(*inside) == A:
            out[A] = len(A) - rank([lab[i] for i in A])
    return out, minimal


def face_numbers(bal, d):
    f = [0] * d
    for n in bal.values():
        need(1 <= n <= d, "nullity")
        f[n - 1] += 1
    return f


def direct(fac, M, d, D):
    """Face numbers of T n ker M from the inequalities of T, by polarity."""
    N = kernel(M, D)                                   # basis of L
    ineq = {tuple(dot(a, b) for b in N) for a in fac.values()}
    pts = sorted(ineq)                                 # conv(pts) is the polar of P
    hull = facets(pts)                                 # facets of polar = vertices of P
    sets = [frozenset(F) for F in hull]
    # a face of the polar is the set of points on it, closed under intersection
    faces, todo = set(sets), list(sets)
    while todo:
        F = todo.pop()
        for G in sets:
            H = F & G
            if H and H not in faces:
                faces.add(H)
                todo.append(H)
    f = [0] * d
    for F in faces:
        f[d - rank([pts[i] for i in F])] += 1          # rank r face <-> dim d-r face
    return f


# ---------------------------------------------------------------- the image complex
def image(bal, minimal, opp, order):
    """Section 2: W(A) for every balanced A, and the checks of Lemma 5."""
    best = {}
    first = {C: min(C, key=order) for C in minimal}
    for A, n in bal.items():
        W = frozenset(first[C] for C in minimal if C <= A)
        best.setdefault(W, set()).add(n)
    for W in best:
        need(frozenset(opp[v] for v in W) in best, "equivariance")
        need(not any(opp[v] in W for v in W), "free action")
        for r in range(1, len(W) + 1):
            for B in combinations(sorted(W), r):
                need(len(B) in best.get(frozenset(B), ()), "Lemma 5")
    return set(best)


def cross(d):
    return [2 ** j * comb(d, j) for j in range(1, d + 1)]


def transverse_bound(D, k):
    return 1 + 2 * sum(comb(D, s) * comb(s - 1, i)
                       for s in range(k + 1, D + 1) for i in range(k, s))


def functionals(D, k, through):
    """k random independent functionals that vanish on the given points."""
    basis = kernel(through, D) if through else kernel([], D)
    if len(basis) < k:
        return None
    for _ in range(20):
        M = []
        for _ in range(k):
            c = [rnd.randint(-2, 2) for _ in basis]
            M.append([dot(c, col) for col in zip(*basis)])
        if rank(M) == k:
            return M
    return None


stat = dict(sections=0, transverse=0, through_vertex=0, not_simplicial=0,
            all_facets=0, crosspolytopes=0, direct=0)


def test_section(pts, fac, faces, M, opp, is_cross, second):
    D, k = len(pts[0]), len(M)
    d = D - k
    lab = [tuple(dot(m, p) for m in M) for p in pts]
    bal, minimal = balanced(faces, lab, k)
    f = face_numbers(bal, d)
    need(sum((-1) ** i * x for i, x in enumerate(f)) == 1 - (-1) ** d, "Euler")
    need(all(x >= c for x, c in zip(f, cross(d))), ("Theorem 1", f))
    N = 1 + sum(f)
    need(N >= 3 ** d and (N > 3 ** d or f[0] == 2 * d), "equality in Theorem 1")
    perm = list(range(len(pts) // 2))
    rnd.shuffle(perm)
    K = image(bal, minimal, opp, lambda v: perm[v // 2])
    g = [sum(len(W) == j for W in K) for j in range(1, d + 1)]
    need(all(x >= y >= c for x, y, c in zip(f, g, cross(d))), "image complex")
    stat["sections"] += 1
    stat["crosspolytopes"] += f[0] == 2 * d
    stat["through_vertex"] += any(not any(x) for x in lab)
    # a face of P of dimension n-1 that is not a simplex
    stat["not_simplicial"] += any(
        sum(C <= A for C in minimal) > n for A, n in bal.items())
    if all(len(A) - n == k for A, n in bal.items()):
        stat["transverse"] += 1
        low = transverse_bound(D, k)
        need(N >= low and (N == low or not is_cross), "Theorem 2")
    if all(F in bal for F in fac):
        stat["all_facets"] += 1
        need(len(faces) <= 3 ** k * (N - 1), "Theorem 3")
    if second:
        stat["direct"] += 1
        need(direct(fac, M, d, D) == f, "second computation")
    return f


def symmetric_polytope(D, n):
    """Vertices listed as v, -v, v', -v', ..."""
    while True:
        half = [[rnd.randint(-3, 3) for _ in range(D)] for _ in range(n)]
        if rank(half) < D:
            continue
        pts = [tuple(s * x for x in v) for v in half for s in (1, -1)]
        if len(set(pts)) < 2 * n:
            continue
        fac = facets(pts)
        if all(len(F) == D for F in fac) and len(set().union(*fac)) == 2 * n:
            return pts, fac


def bipyramid_over_hexagon(D):
    """Free sum of a hexagon and D-2 segments: sections with many parallels."""
    half = [(1, 0), (1, 1), (0, 1)]
    half = [v + (0,) * (D - 2) for v in half]
    half += [tuple(int(i == j) for j in range(D)) for i in range(2, D)]
    pts = [tuple(s * x for x in v) for v in half for s in (1, -1)]
    return pts, facets(pts)


def symmetric_tests():
    plan = [(3, 3, 4), (3, 5, 12), (4, 4, 6), (4, 5, 14), (4, 6, 14), (4, 7, 8),
            (5, 5, 6), (5, 6, 10), (5, 7, 6), (6, 6, 3), (6, 7, 3)]
    for D, n, times in plan:
        for t in range(times):
            if t == 0 and n == D + 1 and D > 3:
                pts, fac = bipyramid_over_hexagon(D)
            else:
                pts, fac = symmetric_polytope(D, n)
            opp = [i ^ 1 for i in range(len(pts))]
            faces = boundary(fac)
            for k in range(0, D):
                for kind in ("generic", "vertex", "face", "faces", "two vertices"):
                    F = [sorted(rnd.choice(sorted(fac, key=sorted)))
                         for _ in range(2)]
                    if kind == "generic":
                        through = []
                    elif kind == "vertex":
                        through = [pts[F[0][0]]]
                    elif kind == "two vertices":
                        through = [pts[F[0][0]], pts[F[0][1]]]
                    else:
                        through = []
                        for G in F[:1 + (kind == "faces")]:
                            G = rnd.sample(G, rnd.randint(2, len(G)))
                            c = [rnd.randint(1, 2) for _ in G]
                            through.append([dot(c, x) for x in
                                            zip(*[pts[i] for i in G])])
                    if D == 6 and kind in ("faces", "two vertices"):
                        continue
                    M = functionals(D, k, through)
                    if M is None:
                        continue
                    second = k and D - k <= 3 and len(fac) <= 26
                    test_section(pts, fac, faces, M, opp, n == D, second)
    print("Symmetric simplicial polytopes of dimension 3 to 6")
    for key, value in stat.items():
        print(f"  {key:16s}{value}")
    need(min(stat.values()) >= 20, "too few examples of some kind")


# ---------------------------------------------------------------- Theorem 9
def fixed_line_tests():
    """Involution x -> (-x_1, ..., -x_{D-1}, x_D); sections inside x_D = 0."""
    done = exceptional = below = 0
    while done < 60:
        D = rnd.choice((3, 4, 4, 5))
        orbits = [[tuple(rnd.randint(-3, 3) for _ in range(D - 1))
                   + (rnd.randint(-2, 2),)] for _ in range(rnd.randint(D - 1, 5))]
        pts = []
        for (v,) in orbits:
            pts += [v, tuple(-x for x in v[:-1]) + v[-1:]]
        if rnd.random() < .6:
            pts.append((0,) * (D - 1) + (rnd.choice((-3, 3)),))
        if len(set(pts)) < len(pts) or rank(pts) < D:
            continue
        # the origin must be interior: it is on the axis, inside the segment
        if not (any(p[-1] > 0 for p in pts) and any(p[-1] < 0 for p in pts)):
            continue
        try:
            fac = facets(pts)
        except ValueError:
            continue
        if len(fac) < D + 1 or any(len(F) != D for F in fac):
            continue
        if any(sum(R <= F for F in fac) != 2 for G in fac
               for R in map(frozenset, combinations(sorted(G), D - 1))):
            continue                                   # origin not interior
        if len(set().union(*fac)) < len(pts):
            continue
        faces = boundary(fac)
        inv = {i: pts.index(tuple(-x for x in p[:-1]) + p[-1:])
               for i, p in enumerate(pts)}
        exc = {i for i in inv if frozenset((i, inv[i])) in faces}
        axis = [0] * (D - 1) + [1]
        for k in range(1, D):
            extra = functionals(D, k - 1, []) if k > 1 else []
            if extra is None or rank(extra + [axis]) < k:
                continue
            M = [axis] + extra
            lab = [tuple(dot(m, p) for m in M) for p in pts]
            bal, _ = balanced(faces, lab, k)
            f = face_numbers(bal, D - k)
            need(all(x >= c for x, c in zip(f, cross(D - k))), ("Theorem 9", f))
            exceptional += bool(exc)
        done += 1
    print(f"Fixed line: {done} polytopes, {exceptional} sections with an orbit "
          "inside a face")
    need(exceptional >= 40, "too few exceptional orbits")
    # The 5-simplex with three pairs of vertices exchanged: labels in the plane.
    lab = [(1, 0), (1, 0), (0, 1), (0, 1), (-1, -1), (-1, -1)]
    faces = {frozenset(c) for r in range(1, 6) for c in combinations(range(6), r)}
    bal, _ = balanced(faces, lab, 2)
    f = face_numbers(bal, 3)
    need(f == [8, 12, 6], "cube")
    print("Section of the 5-simplex, two-dimensional fixed space:", f)


def formula_tests():
    for D in range(1, 12):
        need(transverse_bound(D, 0) == 3 ** D, "k = 0")
        for k in range(D):
            d = D - k
            need(transverse_bound(D, k) >= 3 ** d, "comparison")
            need((transverse_bound(D, k) > 3 ** d) == (d > 1 and k > 0), "strict")
        if D > 1:
            need(transverse_bound(D, 1) == 3 ** D - 2 ** (D + 1) + 2, "k = 1")
        if D > 2:
            need(transverse_bound(D, 2) == 3 ** D - D * 2 ** D, "k = 2")
    need(transverse_bound(5, 2) == 83, "83")
    print("Formulas after Theorem 2: D <= 11")


if __name__ == "__main__":
    formula_tests()
    symmetric_tests()
    fixed_line_tests()
    print("PASS")
