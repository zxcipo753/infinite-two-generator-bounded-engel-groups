#!/usr/bin/env python3
"""Exact, deterministic companion checks for the bounded Engel construction.

Run with Python 3.8 or newer. Only the standard library is used.
The tests check algebra, finite examples, and numerical margins. They do
not decide an infinite group's word problem, verify hyperbolic geometry
by sampling, or certify the analytic proof in the paper.
"""

from collections import defaultdict, deque
from itertools import combinations, product
from math import comb


def require(condition, message="Companion check failed"):
    """Keep every check active under ordinary and optimized Python."""
    if not condition:
        raise AssertionError(message)


def inverse(word):
    return word[::-1].swapcase()


def freely_reduce(word):
    stack = []
    for ch in word:
        if stack and stack[-1] == ch.swapcase():
            stack.pop()
        else:
            stack.append(ch)
    return "".join(stack)


def tower(k):
    w = "b"
    for _ in range(k):
        w = w + "a" + inverse(w)
    return w


def word_identities():
    # e_i(x,y) on one side, W_i(y,yx^-1) on the other.
    engel, w = "x", "yX"
    for i in range(15):
        require(freely_reduce("Y" * i + inverse(w) + "y" * (i+1)) == engel)
        engel = freely_reduce(inverse(engel) + "Y" + engel + "y")
        w = freely_reduce(w + "y" + inverse(w))
    # Expand e_i(t,h) in the alphabet of conjugates t^(h^j).
    # A sign and an index are recorded separately so index 0 is unambiguous.
    v = [(1, 0)]
    for i in range(15):
        require(min(j for _, j in v) == 0 and max(j for _, j in v) == i)
        for j in {0, i}:
            require(sum(t == j for _, t in v) == 1)
        v = [(-s, j) for s, j in v[::-1]] + [(s, j+1) for s, j in v]

    # Aligned rotations. Also test the identities with the current h_i
    # represented by a fresh free letter, to avoid hidden cancellations.
    def shift(i, h):
        return freely_reduce("a" * (i+1) + h + "a" + "A" * i)

    def step(h):
        return freely_reduce(h + "a" + inverse(h))

    def check_triple(i, h):
        s, t, u = shift(i, h), shift(i+1, step(h)), shift(i+2, step(step(h)))
        require(t == freely_reduce("a"+s+"a"+inverse(s)+"a"))
        require(freely_reduce(u+s) == freely_reduce("a"+t+s+"A"))
        require(freely_reduce(t+t) == freely_reduce(t+s+inverse(u+s)+u+t))
        for direction in ("a", "A"):
            f = direction+h+direction
            g = direction+direction+h+direction
            require(freely_reduce(g + inverse(f)) == direction)

    h = "b"
    for i in range(12):
        check_triple(i, h)
        h = step(h)
    for i in range(101):
        check_triple(i, "b")
    print("Free words passed through Engel index 14 and 101 rotation offsets.")


def masks(w):
    # Codes LS, LD, RS, RD are 0, 1, 2, 3 respectively.
    marks = bytearray([255]) * (len(w)+1)
    for i, ch in enumerate(w):
        if ch not in "bB":
            continue
        left, right = i + (ch == "B"), i + (ch == "b")
        require(0 < right < len(w))
        j = right if left < right else right-1
        require(w[j] in "aA")
        destination = int(right == j + (w[j] == "a"))
        require(marks[left] == marks[right] == 255)
        marks[left], marks[right] = destination, 2+destination
    require(255 not in marks)
    for i, ch in enumerate(w):
        if ch in "aA" and marks[i] >= 2:
            src, dst = (i, i+1) if ch == "a" else (i+1, i)
            require(marks[src] == 2 and marks[dst] == 3)
    return marks


def sigma(j):
    require(j != 0)
    return 1 if (j // (j & -j)) % 4 == 1 else -1


def ranges(k):
    spec = zip("bBaA", (0, 2, 1, 3), (k, k+1, k, k+1))
    return {s: (lo, hi - ((hi-lo) % 2)) for s, lo, hi in spec if lo <= hi}


def reflected_paths():
    blocks = {}
    for k in range(19):
        w = tower(k)
        require(len(w) == (1 << (k+1)) - 1)
        h, starts = 0, defaultdict(set)
        for j, ch in enumerate(w, 1):
            starts[ch].add(h)
            e = 1 if ch.islower() else -1
            require(e == sigma(j))
            h += e
        require(h == 1)
        require(starts == {ch: set(range(lo, hi+1, 2))
                          for ch, (lo, hi) in ranges(k).items()})
        if k < 2:
            continue
        marks = masks(w)
        require(set(marks) == set(range(4)))
        require(masks(inverse(w)) == marks[::-1])
        require(marks[0] == marks[-1] == 0)
        for smaller, mask in blocks.items():
            size, back = len(mask), mask[::-1]
            for i in range(0, len(w), size):
                reverse = (i//size) % 2
                require(marks[i:i+size] == (back if reverse else mask))
                if i:
                    require(w[i-1] in "aA" and marks[i-1] == marks[i] == 0)
        blocks[k] = marks
    print("Four position classes, all cuts and signs passed through", len(w), "letters.")

    # Check the parity, endpoint formulas and absence of holes in the
    # step-two progressions without expanding the higher words.
    progressions = {"b": (0, 0)}
    for k in range(1, 10001):
        parts = defaultdict(list)
        for ch, (lo, hi) in progressions.items():
            parts[ch].append((lo, hi))
            delta = 2 if ch.islower() else 0
            parts[ch.swapcase()].append((lo+delta, hi+delta))
        parts["a"].append((1, 1))
        progressions = {}
        for ch, intervals in parts.items():
            intervals.sort()
            lo, hi = intervals[0]
            for p, q in intervals[1:]:
                require(p <= hi+2 and (p-lo) % 2 == (q-lo) % 2 == 0)
                hi = max(hi, q)
            progressions[ch] = lo, hi
        require(progressions == ranges(k))
        if k >= 6 and k % 3 == 0:
            c = k//3
            require(ranges(k-c)["b"][1] >= 2*c-2)
            require(ranges(k-c)["a"][1] >= 2*c-1)
    print("Height recurrence passed through 10,000 levels.")


def grid_alignment():
    ratios = [(i, j) for i in range(128, 391) for j in range(1, 501)
              if i*j == 128**2]
    require(ratios == [(128, 128), (256, 64)])
    for n in (8, 16, 32, 64, 128, 256, 512):
        for m in (n, 2*n):
            accepted = []
            # n and m are n_1 and n_2. Use exactly the exclusions in (21).
            for q in range(-m, m):
                for v in (-1, 1):
                    if all(sigma(j) == v*sigma(j+q) for j in range(1, 2*m+1)
                           if j % m and (j+q) % n):
                        accepted.append((q % (2*m), v))
            require(sorted(accepted) == [(q, 1) for q in range(0, 2*m, 2*n)])
            if n == 128:
                print("Grid", n, m, "accepted (offset, sign)", sorted(accepted))


def free_product_rows():
    # Actual edge labels in C_5 * C_5, including turns by nonunit
    # integer powers at the main vertices. A syllable is (factor,power).
    p = 5
    a, b = ((0, 1),), ((1, 1),)

    def mul(x, y):
        out = list(x)
        for f, j in y:
            if out and f == out[-1][0]:
                j += out.pop()[1]
            if j % p:
                out.append((f, j % p))
        return tuple(out)

    def inv(x):
        return tuple((f, p-i) for f, i in x[::-1])

    def power(x, j):
        z = ()
        for _ in range(j):
            z = mul(z, x)
        return z

    def translate(g, path):
        return [mul(g, h) for h in path]

    paths, words = [[()]], [b]
    for m in range(1, 8):
        before, w = paths[-1], words[-1]
        paths.append(before + translate(w, before[::-1]))
        words.append(mul(mul(w, a), inv(w)))
        acc, prefixes = (), [()]
        for ch in tower(m-1):
            g = a if ch.lower() == "a" else b
            acc = mul(acc, g if ch.islower() else inv(g))
            prefixes.append(acc)
        require(paths[m] == prefixes and acc == w)

    turns = 0
    for m in range(2, len(paths)):
        row, g, width = [], (), 1 << m
        for step, exponent in enumerate((2, 3, 4, 1)):
            row.extend(translate(g, paths[m][::(-1)**step]))
            letter = words[m] if step % 2 == 0 else a
            g = mul(g, power(letter, exponent))
        require(len(set(row)) == 4*width)
        for k in range(1, m):
            r = m-k
            size = 1 << r
            half = size//2
            for i in range(0, len(row), size):
                cell = row[i:i+size]
                if (i//size) % 2:
                    cell.reverse()
                require(translate(inv(cell[0]), cell) == paths[r])
                if i % width == 0:
                    continue
                # Normalize the final incoming edge label to the identity.
                actual = translate(inv(row[i-1]), row[i-half:i+half])
                rot = a if sigma(i//size) == 1 else inv(a)
                require(actual == paths[r-1][::-1] + translate(rot, paths[r-1]))
                turns += 1
    print("Free-product edge labels passed at", turns, "oriented turns.")


def periodic_rows():
    # A second overlap test using the actual turn exponents in C_p * C_p.
    # A shape (a,b,k1,...,k_{l-1}) describes both terminal generators
    # and all internal turns on a bridge of l ordinary edges. Either
    # initial factor type is allowed, fixed by the parity of the offset.
    from math import gcd

    def fold(seq, central):
        return seq+(central,)+tuple(p-j for j in seq[::-1])

    def pattern(a, b, *bridge):
        turns = fold(bridge, b)
        for _ in range(1, m):
            turns = fold(turns, a)
        # The next long edge runs backwards. Zero marks a main vertex
        # where any nonzero exponent is allowed.
        return (0,)+fold(turns, 0)

    def family(length):
        return {s: pattern(*s) for s in product(range(1, p), repeat=length+1)}

    def double(shape):
        a, b = shape[:2]
        return (a, a)+fold(shape[2:], b)

    m = 9
    counts = [0, 0, 0, 0]
    for p, largest in ((3, 4), (5, 3), (7, 2)):
        for length in range(1, largest+1):
            first = family(length)
            n = (2 << m)*length
            require(all(len(row) == n for row in first.values()))
            for width in range(length, largest+1):
                second = family(width)
                k = (2 << m)*width
                joint = n*k//gcd(n, k)
                for x, row in first.items():
                    # One bit for each of the n possible offsets. Repeat
                    # each mask twice to read it modulo n after a shift.
                    masks = {c: sum(1 << i for i, w in enumerate(row) if w in (0, c))
                             for c in range(1, p)}
                    masks = {c: b | (b << n) for c, b in masks.items()}
                    once, twice = double(x), double(double(x))
                    for y, target in second.items():
                        counts[0] += n
                        offsets = (1 << n)-1
                        for j in range(joint):
                            c = target[j % k]
                            if c:
                                offsets &= masks[c] >> (j % n)
                                if not offsets:
                                    break
                        # A nonempty mask has only bit zero. The 4:1
                        # case is deliberately outside the proof's band.
                        require(offsets == int(y in (x, once, twice)))
                        if offsets:
                            counts[1+(x, once, twice).index(y)] += 1
    require(counts == [361332736, 648, 64, 4])
    print("Free-product comparisons, equal, doubled, twice doubled", counts)


def tensor_and_ports():
    # The entire class-three example. Coordinate tuples omit the constant 1.
    p = 5
    mon = ["".join(w) for d in (1, 2, 3) for w in product("XY", repeat=d)]
    cuts = [[(mon.index(w[:j]), mon.index(w[j:])) for j in range(1, len(w))]
            for w in mon]
    identity = (0,)*len(mon)
    x = (1,) + identity[1:]
    y = (0, 1) + identity[2:]

    def mul(a, b):
        return tuple((u+v+sum(a[i]*b[j] for i, j in terms)) % p
                     for u, v, terms in zip(a, b, cuts))

    def power(a, k):
        out = identity
        for _ in range(k):
            out = mul(out, a)
        return out

    def closure(gs):
        known, queue = {identity}, deque([identity])
        while queue:
            g = queue.popleft()
            for t in gs:
                h = mul(g, t)
                if h not in known:
                    queue.append(h)
                    known.add(h)
        return known

    def comm(a, b):
        return mul(mul(power(a, p-1), power(b, p-1)), mul(a, b))

    group = closure((x, y))
    require(len(group) == 3125)
    inv = {a: power(a, p-1) for a in group}
    require(all(mul(a, inv[a]) == identity for a in group))
    z = comm(x, y)
    top = closure((comm(z, x), comm(z, y)))
    require(len(top) == 25 and top == {a for a in group if not any(a[:6])})
    require(all(mul(a, t) == mul(t, a) for a in top for t in (x, y)))

    def conjugate(a, g):
        return mul(mul(inv[g], a), g)

    def degree(a):
        return (a[0]+a[1]) % p

    x_powers = [power(x, i) for i in range(p)]

    def retract(a):
        return x_powers[degree(a)]

    require(all(retract(mul(u, g)) == mul(retract(u), retract(g))
               for u in group for g in (x, y)))
    ports = {}
    for a in (x, y):
        cyclic = [power(a, i) for i in range(p)]
        predicted = {mul(g, t) for g in cyclic for t in top}
        require(len(predicted) == 125)
        for v in cyclic[1:]:
            require({g for g in group if mul(v, g) == mul(g, v)} == predicted)
        for g in predicted:
            # Its central correction disappears from the action on K.
            require(mul(inv[cyclic[degree(g)]], g) in top)
        conjugates = {conjugate(a, g) for g in group}
        require(len(conjugates) == 25)
        for t in conjugates:
            span = [power(t, j) for j in range(p)]
            require([retract(g) for g in span] == x_powers)
            ports[t] = span
    old = set().union(*ports.values())
    require(len(ports) == 50 and len(old) == 201)
    commuting = 0
    for u, v in product(ports, repeat=2):
        if u == v or mul(u, v) != mul(v, u):
            continue
        commuting += 1
        diff = mul(inv[u], v)
        require(diff in top and diff not in old)
        for t in ports[u][1:]:
            for i in range(p):
                require(mul(t, power(diff, i)) in old)
    require(commuting == 200)
    print("Tensor group order", len(group), "ports", len(ports),
          "ordered distinct commuting pairs", commuting)

    # Nontrivial common action of x and y on an elementary abelian K.
    # Use row vectors and right conjugation. The two port projections
    # commute with the action, even for conjugated ports.
    zero = (0, 0, 0)
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

    def add(v, w):
        return tuple((a+b) % p for a, b in zip(v, w))

    def act(v, i):
        a, b, c = v
        return a, (b+i*a) % p, (c+i*b+(i*(i-1)//2)*a) % p

    for v in product(range(p), repeat=3):
        for i, j in product(range(p), repeat=2):
            require(act(act(v, i), j) == act(v, (i+j) % p))
        for i in range(p):
            acc = zero
            for j in range(p):
                acc = add(acc, act(v, i*j))
            require(acc == zero)
    require(act(basis[0], 1) != basis[0])
    for g in group:
        for v in basis:
            require(act(v, degree(g)) == act(v, degree(retract(g))))

    # A table with the b-map prescribed only between two different ports.
    # An element is written u k. The internal a is the first basis vector
    # of K. Conjugation by it adds a-a^u in the K coordinate. The external
    # b sends x^j k to y^j k and is defined on that whole first port.
    k0 = basis[0]

    def move_a(v, i, direction):
        return add(v, tuple(direction*(u-w) for u, w in zip(k0, act(k0, i))))

    def mixed(u, v):
        g, k = u
        h, f = v
        return mul(g, h), add(act(k, degree(h)), f)

    standard = (x_powers, [power(y, i) for i in range(p)])
    a = (identity, k0)
    ai = (identity, tuple(-t % p for t in k0))
    require(mixed(a, ai) == mixed(ai, a) == (identity, zero))
    for j in range(1, p):
        for k in range(1, 10):
            word = tower(k)
            marks = masks(word)
            actual = standard[0][j], zero
            collapsed = zero
            class_values = [set() for _ in range(4)]
            class_values[0].add(actual)
            for i, ch in enumerate(word):
                factor = marks[i]//2
                require(actual[0] == standard[factor][j])
                if ch in "bB":
                    require(factor == int(ch == "B"))
                    actual = standard[1-factor][j], actual[1]
                else:
                    u, ui = (a, ai) if ch == "a" else (ai, a)
                    actual = mixed(mixed(ui, actual), u)
                    collapsed = move_a(collapsed, j, 1 if ch == "a" else -1)
                class_values[marks[i+1]].add(actual)
                require((retract(actual[0]), actual[1]) == (x_powers[j], collapsed))
            require(actual == (x_powers[j], move_a(zero, j, 1)))
            require(all(len({(retract(u), v) for u, v in cls}) == len(cls)
                       for cls in class_values))
    print("Common port action, exponent, and partial-conjugation examples passed.")

    # Repeat the local transport with a nonabelian kernel. Write its
    # Heisenberg elements as (a,b,d) and let both factors act by a shear.
    # The ordinary port is P = K semidirect C_5, written as t^i k.
    # The entire pair stabilizer is the subgroup of U x P with matched
    # degree in the cyclic quotient. We check the two components separately.
    def heis(k, l):
        a, b, d = k
        e, f, j = l
        return (a+e) % p, (b+f) % p, (d+j+a*f-b*e) % p

    def shear(k, i):
        a, b, d = k
        return a, (b+i*a) % p, d

    kernel = list(product(range(p), repeat=3))
    require(heis(basis[0], basis[1]) != heis(basis[1], basis[0]))
    for k, l in product(kernel, repeat=2):
        require(shear(heis(k, l), 1) == heis(shear(k, 1), shear(l, 1)))
    require(all(shear(k, p) == k for k in kernel))

    def pmul(left, right):
        i, k = left
        j, l = right
        return (i+j) % p, heis(shear(k, j), l)

    unit = (0, zero)
    generators = [(1, zero), (0, basis[0]), (0, basis[1])]
    port_elements = list(product(range(p), kernel))
    pinv = {}
    for v in port_elements:
        u = unit
        for _ in range(p-1):
            u = pmul(u, v)
        require(pmul(u, v) == pmul(v, u) == unit)
        pinv[v] = u

    def pconj(v, g):
        return pmul(pmul(pinv[g], v), g)

    layer = set(generators)
    for length in (2, 3, 4):
        layer = {pmul(pinv[v], pconj(v, g)) for v in layer for g in generators}
        require((layer == {unit}) == (length == 4))

    # For a conjugator with U-component g taking a nontrivial
    # coordinate to a standard factor, replace g by that factor's
    # power of the same degree. Its P-component remains unchanged,
    # for every k in K, and conjugation still agrees on the whole port.
    matched = 0
    for factor in (x, y):
        for g in group:
            image = conjugate(factor, g)
            if image not in standard[0] and image not in standard[1]:
                continue
            i = degree(g)
            replacement = power(factor, i)
            require(degree(replacement) == i)
            for v in ports[factor]:
                require(conjugate(v, g) == conjugate(v, replacement))
            for k in kernel:
                inverse_k = tuple(-v % p for v in k)
                for j, l in generators:
                    # Direct normal form for (g k)^-1 (v l) (g k)
                    # in the semidirect product, with degree(v) = j.
                    raw = heis(heis(shear(inverse_k, j), shear(l, i)), k)
                    via_port = pconj((j, l), (degree(replacement), k))
                    require(via_port == (j, raw))
                matched += 1
    require(matched == 31250)
    print("Nonabelian kernel order", len(kernel), "standard-port transports", matched)



def prefix_domains():
    # A and B are right conjugations on the normal first row of UT(5,5).
    # All 1,120 subspaces F are used. Compose partial bijections, requiring
    # every intermediate value, including inverse steps, to remain in F.
    p, dim, c = 5, 4, 4
    vectors = list(product(range(p), repeat=dim))

    def span(rows):
        return {tuple(sum(a*b for a, b in zip(weights, col)) % p
                      for col in zip(*rows))
                for weights in product(range(p), repeat=len(rows))} if rows else {(0,)*dim}

    def subspaces():
        for rank in range(dim+1):
            for pivots in combinations(range(dim), rank):
                free = [(i, j) for i, pos in enumerate(pivots)
                        for j in range(pos+1, dim) if j not in pivots]
                for values in product(range(p), repeat=len(free)):
                    rows = [[int(j == pivot) for j in range(dim)] for pivot in pivots]
                    for (i, j), value in zip(free, values):
                        rows[i][j] = value
                    yield span(rows)

    A, B = {}, {}
    for v in vectors:
        x, y, z, w = v
        A[v] = (x, (y+x) % p, (z+y) % p, (w+z) % p)
        B[v] = (x, (y+x) % p, z, (w+y) % p)
    require(len(set(A.values())) == len(set(B.values())) == len(vectors))
    require(any(A[B[v]] != B[A[v]] for v in vectors))
    total, strict, stable_nonzero = 0, 0, 0
    for F in subspaces():
        total += 1
        word = {t: B[t] for t in F if B[t] in F}
        history = [word]
        for _ in range(4*c+1):
            backwards = {v: k for k, v in word.items()}
            nxt = {k: backwards[A[v]] for k, v in word.items() if A[v] in backwards}
            require(nxt.keys() <= word.keys())
            if nxt.keys() != word.keys():
                strict += 1
            word = nxt
            history.append(word)
        domain = set(history[3*c])
        stable_nonzero += int(len(domain) > 1)
        require({A[t] for t in domain} == domain)
        for j in range(c, len(history)):
            require(all(history[j][t] == A[t] for t in domain))
            if j >= 3*c:
                require(domain == history[j].keys())
    require(total == 1120 and strict > 0 and stable_nonzero > 0)
    print("Prefix domains passed on", total, "subspaces with", strict,
          "strict decreases and", stable_nonzero, "nonzero final domains.")


def cyclic_trace():
    # Discard monomials containing XX or YY. They can never contribute
    # to an alternating coefficient under any further multiplication.
    # For even degrees test cyclic invariance on the entire monomial basis.
    count = 0
    for n in (2, 4, 6):
        p = 5 if n < 6 else 7
        wanted = {"XY"*(n//2), "YX"*(n//2)}
        for letters in product("XY", repeat=n):
            w = "".join(letters)
            for j in range(n+1):
                require((w in wanted) == (w[j:]+w[:j] in wanted))
        for begin in (0, 1):
            for exponents in product(range(1, p), repeat=n):
                coefficients = [[1]+[0]*n for _ in range(2)]
                expected = 1
                for j, exponent in enumerate(exponents):
                    letter = (begin+j) % 2
                    expected = (expected*exponent) % p
                    for d in range(j+1, 0, -1):
                        row = coefficients[(letter-d+1) % 2]
                        row[d] = (row[d]+exponent*row[d-1]) % p
                require(sum(v[n] for v in coefficients) % p == expected != 0)
                require(coefficients[1-begin][n] == 0)
                count += 1
    print("Cyclic trace passed on", count, "cyclically reduced words.")


def heisenberg():
    # The first two x entries and the first y,z determine all five
    # triples once the one-step products are on the X axis and the
    # two-step products have zero x coordinate.
    for p in (3, 5, 7, 11, 13, 17, 19):
        def multiply(t, u):
            x, y, z = t
            a, b, c = u
            return (x+a) % p, (y+b) % p, (z+c+x*b-y*a) % p

        accepted = 0
        for x, r, y, z in product(range(p), repeat=4):
            values = [(x, y, z)]
            for i in range(4):
                a, b, c = values[-1]
                h = r if not i else -values[-2][0] % p
                values.append((h, -b % p, (-c-(a+h)*b) % p))
                require(multiply(values[-1], values[-2])[1:] == (0, 0))
            two = [multiply(a, b) for a, b in zip(values[2:], values)]
            if any(u or w for u, v, w in two):
                continue
            accepted += 1
            require(y == 0 or x == r == 0)
            require((all(multiply(a, b) == (0, 0, 0) for a, b in zip(values[1:], values))
                    or all(q == (0, 0, 0) for q in two)))
        require(accepted == p*p+p-1)
        print("Heisenberg modulus", p, "degenerate solutions", accepted,
              "of", p**4, "initial tuples.")


def projection_examples():
    # Exact trees, without an odd-order restriction. J is the trunk.
    # A point is a coordinate on J followed by an address in its branch.
    # I follows J for q edges, or lies on a branch at gap g when q = 0.
    # When t = q the left branch of hI can follow the right branch of I
    # for a freely prescribed length w. This tests the geometry before
    # imposing the algebraic obstruction to successive reversals.
    def dist(first, second):
        i, x = first
        j, y = second
        if i != j:
            return abs(i-j)+len(x)+len(y)
        k = 0
        while k < min(len(x), len(y)) and x[k] == y[k]:
            k += 1
        return len(x)+len(y)-2*k

    def projections(source, target):
        image = []
        gap = None
        for point in source.values():
            cost, coord = min((dist(point, y), t) for t, y in target.items())
            gap = cost if gap is None else min(gap, cost)
            image.append(coord)
        return min(image), max(image), gap

    counts = [0, 0, 0]
    for t in range(1, 7):
        for q in range(2*t+3):
            for g in (range(4) if q == 0 else [0]):
                lengths = range(2*t+3) if q == t else [0]
                for w, sign in product(lengths, (1, -1)):
                    n = q+w+2*t+4
                    trunk = {i: (i, "") for i in range(-n, n+1)}
                    first, second = {}, {}
                    for i in range(-n, n+1):
                        r = sign*i
                        foot = max(0, min(q, r))
                        depth = abs(r-foot)
                        ray = "L" if r < 0 else "R"
                        first[i] = foot, "G"*g + ray*depth
                        if q == t and r < 0:
                            addr = "R"*min(depth, w) + "Z"*max(0, depth-w)
                        else:
                            addr = "G"*g + ray*depth
                        second[i] = foot+t, addr
                    require(projections(first, trunk) == (0, q, g))
                    require(projections(second, trunk) == (t, q+t, g))
                    left, right, gap = projections(trunk, first)
                    require((right-left, gap) == (q, g))
                    l2, r2, g2 = projections(second, first)
                    counts[(q > t)-(q < t)+1] += 1
                    if q < t:
                        require(g2 == 2*g+t-q and r2 == l2)
                    elif q > t:
                        require(g2 == 0 and r2-l2 == q-t)
                    else:
                        v = right if sign == 1 else left
                        require(g2 == 0 and r2-l2 == w)
                        require((l2 if sign == 1 else r2) == v)
                        for u in range(w+1):
                            require(second[v-sign*t-sign*u] == first[v+sign*u])
                        for k in (1, 2):
                            if w >= k*t:
                                for j in (0, k):
                                    # First shift by -sign*t on I, apply h,
                                    # then shift by -k*sign*t on I.
                                    start = v-j*sign*t
                                    via_h = second[start-sign*t]
                                    require(via_h == first[v+j*sign*t])
                                    require(v+j*sign*t-k*sign*t == v-(k-j)*sign*t)
    print("Tree cases (short overlap, resonance, long overlap)", counts)


DIMENSION = 5
ORIGIN = (0,)*DIMENSION


class Polynomial:
    """Sparse integer polynomial in five indeterminates."""

    def __init__(self, coefficients):
        self.terms = {e: k for e, k in coefficients.items() if k}

    @classmethod
    def variable(cls, i):
        return cls({tuple(int(i == j) for j in range(DIMENSION)): 1})

    @classmethod
    def coerce(cls, other):
        if isinstance(other, int):
            return cls({ORIGIN: other})
        require(isinstance(other, cls))
        return other

    def __add__(self, other):
        result = self.terms.copy()
        for e, k in self.coerce(other).terms.items():
            result[e] = result.get(e, 0)+k
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({e: -k for e, k in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        result = defaultdict(int)
        z = self.coerce(other)
        for e, k in self.terms.items():
            for u, j in z.terms.items():
                result[tuple(a+b for a, b in zip(e, u))] += k*j
        return Polynomial(result)

    __rmul__ = __mul__

    def __pow__(self, n):
        require(n >= 0 and isinstance(n, int))
        ans = self.coerce(1)
        for _ in range(n):
            ans = ans*self
        return ans

    def positive_above(self, floors):
        # Substitute variable_i = floor_i + nonnegative remainder_i.
        # Nonnegative coefficients and strictly positive constant term
        # prove strict positivity throughout this entire orthant.
        terms = self.terms
        for i, floor in enumerate(floors):
            result = defaultdict(int)
            for e, k in terms.items():
                exponent = e[i]
                for degree in range(exponent+1):
                    m = e[:i] + (degree,) + e[i+1:]
                    result[m] += k*comb(exponent, degree)*floor**(exponent-degree)
            terms = {e: v for e, v in result.items() if v}
        return terms.get(ORIGIN, 0) > 0 and all(v >= 0 for v in terms.values())


def symbolic_reversals():
    # Polynomial identities over the integers. For the Heisenberg law,
    # c_i is the central coordinate forced to be zero by a two-step product.
    x, r, y, z, _ = [Polynomial.variable(i) for i in range(DIMENSION)]
    xx = [x, r, -x, -r, x]
    yy = [y, -y, y, -y, y]
    zz = [z]
    for i in range(4):
        zz.append(-zz[-1]-(xx[i]+xx[i+1])*yy[i])
    cc = []
    for i in range(3):
        residual = zz[i]+zz[i+2]+xx[i+2]*yy[i]-yy[i+2]*xx[i]
        require(not (residual-2*(zz[i]-(xx[i]-xx[i+1])*yy[i])).terms)
        cc.append(residual)
    require(not (cc[2]-cc[0]-4*x*y).terms)
    require(not (cc[0]+2*cc[1]+cc[2]-4*r*y).terms)
    print("Integer coefficient identities for both reversal eliminations passed.")


def reversal_tolerances():
    """Exact affine consequences of the geometric estimates in Section 9.

    Divide distances by D. The geometric premises about projections and
    displacements are inputs. All real parameters satisfying the indicated
    inequalities are covered, including both orientations and all signs.
    """
    from math import gcd

    def row(form, strict=False):
        # First coefficient is the constant. Test a linear form >= 0 or > 0.
        form = Polynomial.coerce(form)
        require(all(sum(e) <= 1 for e in form.terms))
        keys = [ORIGIN]+[tuple(int(j == i) for j in range(DIMENSION))
                         for i in range(DIMENSION)]
        return tuple(form.terms.get(e, 0) for e in keys), strict

    def feasible(rows):
        # Eliminate one real variable at a time by comparing each lower
        # bound with each upper bound. A strict inequality stays strict
        # when added to any weak inequality with positive multipliers.
        system = set(rows)
        for _ in range(DIMENSION):
            if not system:
                return True
            index = min(range(1, len(next(iter(system))[0])), key=lambda j:
                        sum(r[j] > 0 for r, _ in system)*sum(r[j] < 0 for r, _ in system))
            pos, neg, zero = [], [], set()
            for terms, flag in system:
                k = terms[index]
                rest = terms[:index]+terms[index+1:]
                if k:
                    (pos if k > 0 else neg).append((abs(k), rest, flag))
                else:
                    zero.add((rest, flag))
            system = zero
            for (a, f, sf), (b, g, sg) in product(pos, neg):
                terms = tuple(b*x+a*y for x, y in zip(f, g))
                divisor = 0
                for k in terms:
                    divisor = gcd(divisor, k)
                system.add((tuple(k//(divisor or 1) for k in terms), sf or sg))
        return all(r[0] > 0 if strict else r[0] >= 0 for r, strict in system)

    tests = []

    def imply(assume, conclusions, strict=False):
        rows = [row(f) for f in assume]
        require(feasible(rows), "inconsistent premises")
        for f in conclusions:
            require(not feasible(rows+[row(-f, not strict)]), "unproved affine bound")
            tests.append(1)

    def within(f, radius):
        return [radius-f, radius+f]

    t, p, x, y, z = [Polynomial.variable(i) for i in range(DIMENSION)]
    require(feasible([row(t, True), row(1-t, True)]))
    require(feasible([row(t), row(-t)]) and not feasible([row(t, True), row(-t)]))
    D = 10**8
    H, W, minimum = 10**8, 10**12, 10**17
    require(H*D == 10**16 and W*D == 10**20 and minimum*D == 10**25)

    # Put l = 0, r = p. The projections of a matched pair on the old
    # axes have coordinates x and y. The projection of the h-image of
    # the second one has coordinate z. Keep both projection errors.
    length = [t-minimum]+within(p-t, H+1000)
    faces = length+[x, p-x, y, p-y]+within(z-y-t, 500)+within(z-x, 40)
    imply(faces, within(x-p, 2*H)+within(y, 2*H))
    imply(length, [p-4*H, t-6*H, p-t+6*H-30000-4*H,
                   4*H-30000-2*H-100], True)
    require(2*(H+1000)+20200 <= 3*H)
    require(3*H+8 <= 4*H)
    # The two signed parameters in (27). Distances compare their
    # absolute values, so four different sign choices have to be tested.
    for left, right in product((-1, 1), repeat=2):
        assume = [x+4*H, 6*H-y, left*x, right*y]+within(left*x-right*y, 4*H)
        imply(assume, within(x+y, 16*H))
    require(16*H+8 < 20*H)
    require(max(4*H+100, 3*H+30) <= 5*H)
    require(5*H+100 < 6*H and 20*H+2*6*H <= 100*H)
    # With q' >= t-H, the middle two test parameters are far from
    # the ends and cannot match with both orientations.
    imply([t-minimum, p-t+H], [p-2*(100*H+10000), p-20*(5*H+1000)], True)

    # If the run exits above t+H, use the no-restart upper bound
    # q' < 2t-4H and (25). After opening a gap use (24).
    imply([t-minimum, p-t-H, 2*t-4*H-p]+within(x-p+t, H//2),
          [t-H-x], True)
    imply([t-minimum, x, t-H-x, y, z-(2*y+t-x-H//2)], [z-H//2])
    imply([t-minimum, x, 200-x, y-10, z-(2*y+t-x-H//2)], [2*z-4*y-t], True)
    imply([t-minimum, p-t-H]+within(x-p+t, H//2), [2*p-2*x-t], True)

    # Align the exchanges and apply the apex separation test.
    require(100*H+2*4*H+400 < 200*H)
    require(7*12*H == 84*H and 200*H+2*(84*H+200) < 1000*H)
    for e in (200*H, 1000*H):
        imply([t-minimum], [t-10*W-3*e, t-2*(e+W)-10], True)
    print(len(tests), "affine reversal implications and the accumulated errors passed.")


def first_relations():
    """Compare every cyclic offset on the four oriented axes at small sizes."""
    for b in range(1, 17):
        def relation(u, v):
            U, V = u.upper(), v.upper()
            return u + "".join(u + v*(4*j-3) + U + V*(4*j-2)
                               + u + V*(4*j-1) + U + v*(4*j)
                               for j in range(1, b+1))

        windows = set()
        for x, y in (("a", "b"), ("b", "a")):
            r = relation(x, y)
            require(r.count(x)-r.count(x.upper()) == 1)
            require(r.count(y) == r.count(y.upper()))
            require(len(r) == 8*b*b + 6*b + 1 and freely_reduce(2*r) == 2*r)
            for word in (r, inverse(r)):
                periodic = word * (2 + 20*b//len(word))
                for i in range(len(word)):
                    window = periodic[i:i+20*b]
                    require(len(window) == 20*b and window not in windows)
                    windows.add(window)
    print("Initial exponent sums and oriented periods passed for b = 1 through 16.")


def numerical_margins():
    # The fixed sizes up to the cone radius fit in ordinary integers.
    # The variables below stand for C0, C1/C0, ceil(sinh(rho))/C1, 2^m, and
    # a translation length t >= s/100. No enormous power is expanded.
    D = 10**8
    b0 = 10**7*D
    W = 10**5*b0
    s = 10**7*W
    T = 10**4*s
    b1 = 100*s
    rho = 10**6*b1
    H = 10**1010              # 1/eta
    H0 = 10**8*D              # tolerance for the projections
    require((b0, W, s, T, b1, rho) == tuple(10**i for i in (15, 20, 27, 31, 29, 35)))
    power0, power1 = 100000*b0, 100000*b1
    require(power0 == 10**20 and power1 == 10**34)
    require(power1 < rho and rho >= 10**35)
    require(100000 > 2*105+2)   # C(b) dominates 4*4^(105 b).
    require(min(power0, power1-power0, rho-power1) > 6000)
    require(2**6000 > 10**50)
    # c >= 10^1018, so m > 6000 too.
    require(3*10**8*H > 6000)
    X, Y, Z, N, t = [Polynomial.variable(i) for i in range(DIMENSION)]
    floors = (10**50,)*4 + (s//100,)
    checks = []

    def gt(left, right, name):
        proof = Polynomial.coerce(left) - right
        require(proof.positive_above(floors), name)
        checks.append(name)

    C0 = X
    C1 = X*Y
    F = X*Y*Z                 # ceil(sinh(rho))
    c = 10**8*F*H
    m = 3*c+12
    A = 10**6*(c+10)*C0
    scale_sum = A+rho+T+c+H
    ell = 10**120*N*scale_sum**2
    L = N*ell
    J = H*L                   # 1/epsilon
    P = 10**6*C0*F*J**2+c
    U = C1*J

    def B(d):
        return A+100*(c+12)*(d+b0)

    R0 = c*C0
    n = 4*R0+m+c+2
    R = 10**20*N*rho
    M = 10**20*R

    gt(C0, 10**6*b0, "radial projection")
    gt(C1, 10**6*T, "second radial projection")
    gt(rho, 10**5*b1+1000, "ball separation")
    gt(c, 10**6, "class")
    gt(m, 6000, "dyadic factor")
    gt(4*c, m, "upper bound on dyadic height")
    gt(A, 10**5*(c+12)*C0, "base acylindricity")
    gt(c**3, A, "upper bound on base acylindricity")
    gt(2*c**3, scale_sum, "upper bound on distance sum")
    gt(J, 10**1000*D, "input hyperbolicity")
    gt(J, 10**4*(rho+D**2+1), "rescaled errors")
    gt(H, 2000*10**1000, "overlap after rescaling")
    gt((A-200*b0)*J, B(C0*J), "propagation of acylindricity")
    gt(T*C0, 1, "stable length propagation")
    gt(W, 20000*b0+2000*D, "width")
    gt(W, 3000*b0+40*D, "control of squares")
    gt(rho, 100*W, "finite subgroup errors")
    gt(J, 3*rho+34*D, "finite group near its center")
    gt(J, W+1104*D, "base projection to axis")
    gt(P-c, 40*F*C0*J**2, "axial old-image gap")
    gt(c*(99*L-100*R), 4000*F*J, "pair old-image gap")
    gt(ell, 10**10*M, "displacement tolerance below a short edge")
    gt(ell, 100*A+3*s, "separation of test points")
    gt(ell, 10**7*D, "bridge approximation")
    gt(R, 10**10*N*rho, "accumulated path errors")
    gt(M, 10**9*R+T+200*D, "endpoint test margins")
    gt(L, 1000*B(10*M), "acylindricity on a half edge")
    gt(L, 1000*B(2*T+10**6*D), "axial overlaps")
    gt(99*L, 100*2*10**9*R, "integer product in the spacing test")
    gt(99*L, 100*256*(3*10**8*R+4*rho), "no opposite phases")
    gt(99*L, 100*20*(20000*R+R), "strict nesting gap")
    gt(2*(99*L-100*R), 100*(L+4*T), "pair stable lengths")
    gt(s, 10**6*W+10**9*H0, "aligned exchange tolerances")
    gt(s, 10**6*D, "short-length growth")
    gt(U, ell+3*s, "energy budget")
    gt(t*R0, 4*(B(10*t)+1000*D), "initial projection count")
    gt(R0, 2*(30+10*c), "translation exit count")
    gt(R0, 20*c, "geometric growth exit count")
    gt(3*R0, R0+1+20*c, "one-step lift count")
    gt(n-1, 4*R0+m+c, "Engel index")
    gt(8*c*C0, n, "index comparison")
    b = N*scale_sum**2
    gt(J, H*(40*T*b+10*D), "initial axis overlap")
    gt(2*T*b**2, 40*F*J, "initial relation length")
    gt(c, C0+C1+F+H+2*W+2*D+10**6, "input sizes for logarithms")

    # The short-chord and orbit estimates of Section 6.2.
    big = 10**1000
    require(2*5*10+4 <= 4*26)
    require(5*big+2*(14+104) < 8*big)
    require(1200*b0+1 < 1300*b0)
    require(2*(1300*b0+1)+202*b0 < 3000*b0)
    require((1300+4*3000+1300)*b0+1 < 15000*b0)
    require((15000+200)*b0+200*D < 20000*b0)
    require(2*(100*b0+1200*b0+1)+1 < 3000*b0)
    # The local comparison in Appendix A.
    radius, inv_step, cap = 10**15, 10**30, 10**60
    require(100*(3*radius*inv_step+10) < cap)
    require(100*3*radius < inv_step**2)
    require(2*cap+4 < big//10**900)
    require(20*cap**2+11 < 10**150)
    require(100*(cap+1) < 10**750)
    require(radius > 10**7*10 and 50*10**5 < big*radius)
    require(600*10**5 < D and 10**30*10**5 < 2*rho)
    print(len(checks), "scale inequalities and the chord and finite-tree margins passed.")


def index_bound():
    # All the inequalities in this function bound binary exponents.
    # e < 11/4 by summing to 1/3! and bounding the rest by a
    # geometric series of ratio 1/5. Thus ceil(sinh rho) < 2^(3*rho/2).
    require(8*4*24 + 3*5 < 11*3*24 and 11**2 < 8*4**2)
    rho = 10**35
    require(10**1018 < 2**4072)
    require(3*rho//2 + 4072 + 3 + 10**20 < 10**36)
    # 2^24 * 4 * 10^120 * c^6 < 2^c for all c >= 10^6.
    # Check the initial case and compare successive ratios.
    base = 10**6
    require(2**24 * 4 * 10**120 * base**6 < 2**base)
    require((base+1)**6 < 2*base**6)
    # L < 2^(7c). Each of 1/eta, C0, C1, F and 10^6 is below 2^c.
    log_L = 2*3 + 1         # 2*m contributes 6*c, the remaining factors < 2^c
    log_J = log_L + 1       # 1/epsilon = L/eta
    log_U = 1 + log_J       # U0 = C1/epsilon
    log_P = 3 + 2*log_J + 1  # three factors, J^2, and the summand c
    require(log_U == 9 and log_P == 20 and log_P < 4*10**6)
    # Every two steps of the 3/2 growth phase more than double.
    require(3*3 > 2*2*2 and 2*log_U*base+2 < 20*base)
    print("Index n < 2^(10^36) and prime threshold P < 2^n.")


if __name__ == "__main__":
    word_identities()
    reflected_paths()
    grid_alignment()
    free_product_rows()
    periodic_rows()
    tensor_and_ports()
    prefix_domains()
    cyclic_trace()
    heisenberg()
    symbolic_reversals()
    projection_examples()
    reversal_tolerances()
    first_relations()
    numerical_margins()
    index_bound()
    print("All companion checks passed. The geometric and limit arguments are analytic.")

