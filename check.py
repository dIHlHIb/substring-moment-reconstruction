"""Finite audits independent of the probabilistic estimates. Python 3.9+."""
from itertools import product, combinations
from collections import defaultdict
from functools import lru_cache


def check(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def data(x, full=False):
    out = []
    for length in range(1, len(x)+1):
        row = [sum(x[j:j+length]) for j in range(len(x)+1-length)]
        out.append(tuple(sorted(row)) if full else (sum(row), sum(w*w for w in row)))
    return tuple(out)


def prefix(x):
    h = [0]
    for a in x:
        h.append(h[-1]+a)
    return h


def audit(x, y):
    h = [a-b for a,b in zip(x,y)]
    g = [a-b for a,b in zip(x,reversed(y))]
    n = len(h)
    check(any(h) and any(g))
    for u in (h,g):
        check(u == [-i for i in u[::-1]])
    H,G = prefix(h),prefix(g)
    # Ordinary convolution vs multiplication of the pointwise product by U_N.
    for j in range(2*n+1):
        I = range(max(0,j-n),min(n,j)+1)
        check(sum(H[i]*G[j-i] for i in I) == sum(H[i]*G[i] for i in I))
    # Zero cyclic convolution of difference strings (leading zero).
    a,b = [0]+h,[0]+g
    for j in range(n+1):
        check(sum(a[i]*b[j-i] for i in range(n+1)) == 0)


def divrem(a, b):
    """Division by a monic polynomial in ascending coefficient order."""
    check(b[-1] == 1)
    a = list(a)
    k = len(b)-1
    q = [0]*(len(a)-k)
    for i in reversed(range(len(q))):
        q[i] = a[i+k]
        for j,c in enumerate(b):
            a[i+j] -= c*q[i]
    return tuple(q),tuple(a[:k])


@lru_cache(None)
def phi(n):
    a = (-1,)+(0,)*(n-1)+(1,)
    for d in range(1,n):
        if n%d == 0:
            a,r = divrem(a,phi(d))
            check(not any(r))
    return a


def multiply(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            out[i+j] += u*v
    return out


def decoder_test(n, moments):
    # Independent finite substitute for algebraic factoring and CRT.
    # Only ternary antisymmetric differences are tabulated. No source bits
    # or true signs are given to the reconstruction loop.
    N = n+1
    ds = [d for d in range(3,N+1) if N%d == 0]
    tables = {d:defaultdict(set) for d in ds}
    inverse = {}
    for a in product((-1,0,1),repeat=n//2):
        v = (0,)+a+(0,)*(n%2)+tuple(-u for u in a[::-1])
        residues = []
        for d in ds:
            r = divrem(v,phi(d))[1]
            residues.append(r)
            key = divrem(multiply(r,r),phi(d))[1]
            tables[d][key].add(r)
        check(tuple(residues) not in inverse)
        inverse[tuple(residues)] = v
    for table in tables.values():
        for roots in table.values():
            r = next(iter(roots))
            check(roots == {r,tuple(-u for u in r)})
    for key, answer in moments.items():
        A = [0]+[u for u,w in key]
        mirror = [2*A[k]-A[k-1]-A[k+1] for k in range(1,n)]
        mirror.append(2*A[n]-A[n-1])
        s = prefix(mirror)
        D = [0]*(2*n+1)
        for k,(_,w) in enumerate(key,1):
            z = 4*w-sum((s[i+k]-s[i])**2 for i in range(N-k))
            check(z%2 == 0)
            D[n-k] = D[n+k] = z//2
        polynomial = multiply(D,[-1,2,-1])
        choices = [tables[d][divrem(polynomial,phi(d))[1]] for d in ds]
        found = set()
        for signs in product(*choices):
            residues = dict(zip(ds,signs))
            valid = True
            for d in ds:
                odd = N//d
                while odd%2 == 0:
                    odd //= 2
                if odd == 1:
                    continue
                p = next(p for p in range(3,odd+1,2) if odd%p == 0)
                reduced = divrem(residues[d*p],phi(d))[1]
                if any((i-j)%p for i,j in zip(residues[d],reduced)):
                    valid = False
                    break
            if not valid or signs not in inverse:
                continue
            v = inverse[signs]
            twice = [a+b for a,b in zip(mirror,v[1:])]
            if all(j in (0,2) for j in twice):
                x = tuple(j//2 for j in twice)
                if data(x) == key:
                    found.add(x)
        check(found == set(answer) | {x[::-1] for x in answer})


def exhaustive(n):
    moments = defaultdict(list)
    complete = defaultdict(list)
    for x in product(range(2), repeat=n):
        if x > x[::-1]:
            continue
        moments[data(x)].append(x)
        complete[data(x,True)].append(x)
    for group in moments.values():
        for x,y in combinations(group,2):
            audit(x,y)
    def ambiguous(d):
        return sum(1+(x != x[::-1]) for g in d.values() if len(g)>1 for x in g)
    a,b = ambiguous(moments),ambiguous(complete)
    check(a >= b)
    if n < 8:
        check(a == 0)
    if n == 8:
        check((a,b) == (4,4))
    if n == 11:
        check((a,b) == (24,16))
        u,v = (tuple(map(int,t)) for t in ("00100111001", "00110110001"))
        check(data(u) == data(v) and data(u,True) != data(v,True))
        check([sum((-1)**w for w in data(t,True)[2]) for t in (u,v)] == [-5,3])
        # An allowed order with neither side nonzero (N=12, d=6).
        u,v = (tuple(map(int,t)) for t in ("01001001101", "01101001001"))
        check(data(u,True) == data(v,True))
        for y in (v, v[::-1]):
            h = [0]+[a-b for a,b in zip(u,y)]
            check(any(h) and not any(divrem(h,phi(6))[1]))
    if n == 12:
        check((a,b) == (0,0))
    decoder_test(n, moments)
    print(n, a, b, len(moments), len(complete))


def interleaving():
    for m in range(3,9):
        for s in product((0,1), repeat=m-1):
            if s == s[::-1]:
                continue
            def word(bits):
                return tuple(v for c in bits for v in (0,1,c))+(0,1)
            x, y = word(s), word(s[::-1])
            check(data(x,True) == data(y,True))
            audit(x,y)


if __name__ == "__main__":
    # At order 4 in an eight-point cycle the two doubled indices coincide.
    # Here b_i = (-1)^i/4, so the full-cycle energy is 4r/N.
    from fractions import Fraction
    check(sum(Fraction((-1)**i,4)**2 for i in range(8)) == Fraction(4,8))
    print("n ambiguous_moment_words ambiguous_full_words moment_keys full_keys")
    for n in range(1,13):
        exhaustive(n)
    interleaving()
    print("All collision, finite decoding and interleaving checks passed")
