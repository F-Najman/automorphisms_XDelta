# Checks of the claims of Remark 8.3 (rem:hurwitz) of "Automorphisms of the modular curves X_Delta(N)":
# 1. for 10 curves of Table 1 (table:small), the genus, and all n = k*m <= 84(g-1) (k >= 2, m = number of modular
#    automorphisms) with the branch data a <= b <= c (dividing n, 1/a+1/b+1/c = 1-(2g-2)/n) allowed by
#    Riemann-Hurwitz when n > 12(g-1);
# 2. the elements gamma: they normalize Gamma_Delta(N), their exact orders in Nor/Gamma-bar, their fixed points,
#    and the order m of the group they generate together with the standard normalizer elements;
# 3. for N = 128: the orders of the centralizers of t^4 and y^2 in the group G of modular automorphisms.
# Run with Sage's python3. Every claim is checked with assert; the script ends with ALL_CLAIMS_VERIFIED.
from fractions import Fraction as F
from sage.all import GammaH, gcd, sqrt, QQbar, divisors, Integer
import sys

def prim(A):
    a, b, c, d = A
    g = gcd(gcd(a, b), gcd(c, d))
    if a < 0 or (a == 0 and (b < 0 or (b == 0 and c < 0))):
        g = -g
    return (a // g, b // g, c // g, d // g)
def mul(A, B):
    a, b, c, d = A; e, f, g, h = B
    return prim((a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h))
def adj(A):
    a, b, c, d = A
    return prim((d, -b, -c, a))
def det(A):
    return A[0]*A[3] - A[1]*A[2]

class Curve:
    def __init__(self, N, gens):
        self.N = N
        D = {1}
        frontier = [x % N for x in gens + [N - 1]]
        D = set()
        todo = [1]
        while todo:
            x = todo.pop()
            if x in D: continue
            D.add(x)
            for y in frontier: todo.append(x * y % N)
        self.Delta = D
        G = GammaH(N, sorted(D))
        self.gens = [tuple(int(x) for x in g.matrix().list()) for g in G.generators()]
        self.index = G.index()
    def inGamma(self, A):
        # A primitive; projectively in Gamma_Delta(N) iff det 1, N | c, d mod N in Delta (Delta contains -1)
        a, b, c, d = A
        return det(A) == 1 and c % self.N == 0 and (d % self.N) in self.Delta
    def same(self, A, B):
        return self.inGamma(mul(adj(A), B))
    def normalizes(self, A):
        Ai = adj(A)
        for g in self.gens:
            if not self.inGamma(mul(mul(A, g), Ai)): return False
            if not self.inGamma(mul(mul(Ai, g), A)): return False
        return True
    def order(self, A, bound=1000):
        P = A
        for k in range(1, bound):
            if self.inGamma(P): return k
            P = mul(P, A)
        return None
    def closure(self, gens, limit=5000):
        els = [(1, 0, 0, 1)]
        i = 0
        while i < len(els):
            for g in gens:
                x = mul(els[i], g)
                if not any(self.same(x, y) for y in els):
                    els.append(x)
                    if len(els) > limit: return els
            i += 1
        return els

def fixed_point(A):
    a, b, c, d = A
    Dm = det(A)
    tr = a + d
    disc = tr**2 - 4*Dm
    if c == 0: return 'oo' if a != d else None
    if disc == 0: return f"cusp {Integer(a - d)/(2*c)}"
    return f"({a - d} + sqrt({disc}))/{2*c}  = {Integer(a-d)/(2*c)} + i*sqrt({-disc})/{abs(2*c)}"

def standard_gens(C):
    N = C.N
    gens = [prim((0, -1, N, 0))]                       # Fricke
    for dd in range(1, N):                             # diamonds: one matrix in Gamma_0(N) per class
        if gcd(dd, N) != 1 or dd in C.Delta: continue
        # find (a b; N c, dd) with a*dd - b*N*c0 = 1: take c = N, solve a*dd - b*N = 1
        a = Integer(dd).inverse_mod(N); b = (a*dd - 1) // N
        gens.append(prim((int(a), int(b), N, dd)))
    for Q in divisors(N):                              # Atkin-Lehner W_Q for Q || N
        Q = int(Q)
        if Q in (1, N) or gcd(Q, N // Q) != 1: continue
        # W_Q = (Q x; N y Q) with det Q: Q*Q*y - x*N = Q  ->  Q*y - x*(N//Q) = 1
        y = Integer(Q).inverse_mod(N // Q); x = (Q*y - 1) // (N // Q)
        gens.append(prim((Q, int(x), N, int(Q*y))))
    for h in range(2, N + 1):                          # translations by 1/h with h^2 | N
        if N % (h*h) == 0: gens.append(prim((h, 1, 0, h)))
    return [g for g in gens if C.normalizes(g)]


def triples(n, target):
    out = []
    divs = [d for d in range(2, n+1) if n % d == 0]
    for a in divs:
        if F(3, a) < target: break          # a <= b <= c needs 3/a >= target
        for b in divs:
            if b < a: continue
            r = target - F(1, a) - F(1, b)  # = 1/c; increases with b
            if r <= 0: continue
            if r > F(1, b): break           # then c < b for this and all larger b
            if r.numerator == 1 and n % r.denominator == 0:
                out.append((a, b, r.denominator))
    return out

# ---- 1. genus and Riemann-Hurwitz ----
curves = [  # N, Delta generators (as in table:small), g, m, expected {n: [(a,b,c)]} for k*m <= 84(g-1), n > m
  (36,  [23],      3,  48,  {96: [(2, 3, 8)], 144: []}),
  (48,  [37, 47],  5,  96,  {192: [(2, 3, 8)], 288: []}),
  (49,  [27],      3,  168, {}),
  (50,  [29],      4,  120, {240: []}),
  (64,  [25, 63],  5,  192, {}),
  (72,  [47, 37],  9,  192, {384: [(2, 3, 8)], 576: []}),
  (75,  [59],      17, 240, {480: [(2, 3, 10)], 720: [], 960: [], 1200: []}),
  (128, [25, 127], 17, 256, {512: [], 768: [(2, 3, 8)], 1024: [], 1280: []}),
  (144, [11, 71],  25, 576, {1152: [(2, 3, 8)], 1728: []}),
  (192, [91, 191], 41, 384, {768: [(2, 3, 16)], 1152: [], 1536: [], 1920: [(2, 3, 8)], 2304: [], 2688: [], 3072: []}),
]
for N, gens, g, m, expected in curves:
    G = GammaH(N, [x % N for x in gens + [N - 1]])
    assert G.genus() == g, (N, G.genus())
    found = {}
    k = 2
    while k * m <= 84 * (g - 1):
        n = k * m
        assert n > 12 * (g - 1), (N, n)          # every candidate is in the triangle range
        found[n] = sorted(triples(n, 1 - F(2 * g - 2, n)))
        k += 1
    assert found == expected, (N, found)
    print(f"N={N} Delta=<-1,{gens}> g={g} m={m} 84(g-1)={84*(g-1)} 12(g-1)={12*(g-1)} candidates n>m: {found}")

# ---- 2. the elements ----
cases = [
  # N, Delta gens, m, element, expected order, expected fixed point
  (36,  [23],      48,  (-5, 3, -12, 7),   6,  "cusp 1/2"),
  (48,  [37, 47],  96,  (12, -1, 48, 0),   6,  "(12 + sqrt(-48))/96  = 1/8 + i*sqrt(48)/96"),
  (72,  [47, 37],  192, (1, 0, 12, 1),     6,  "cusp 0"),
  (75,  [59],      240, (15, -1, 75, 0),   6,  "(15 + sqrt(-75))/150  = 1/10 + i*sqrt(75)/150"),
  (144, [11, 71],  576, (12, 1, 0, 12),    12, None),
  (192, [91, 191], 384, (24, -1, 192, 0),  6,  "(24 + sqrt(-192))/384  = 1/16 + i*sqrt(192)/384"),
  (128, [25, 127], 256, (0, -1, 128, 16),  4,  "(16 + sqrt(-256))/-256  = -1/16 + i*sqrt(256)/256"),
  (128, [25, 127], 256, (8, 1, 0, 8),      8,  None),
]
for N, gens, m, A, k, fp in cases:
    C = Curve(N, gens)
    A = prim(A)
    assert C.normalizes(A), N
    assert C.order(A) == k, (N, C.order(A))
    f = fixed_point(A)
    assert (f == fp) or (fp is None and A[2] == 0), (N, f)   # translations fix oo
    G = C.closure(standard_gens(C) + [A])
    assert len(G) == m, (N, len(G))
    print(f"N={N} element={A} normalizes, order {k}, fixed point {f if fp else 'oo'}, generated group of order {len(G)} = m")
for N, gens, m in [(49, [27], 168), (50, [29], 120), (64, [25, 63], 192)]:
    C = Curve(N, gens)
    assert len(C.closure(standard_gens(C))) == m
    print(f"N={N}: the standard normalizer elements generate a group of order m={m}")

# ---- 3. N = 128 ----
C = Curve(128, [25, 127])
t = prim((8, 1, 0, 8)); y = prim((0, -1, 128, 16))
G = C.closure(standard_gens(C) + [y])
assert len(G) == 256
def pw(A, k):
    P = (1, 0, 0, 1)
    for _ in range(k): P = mul(P, A)
    return P
t4, y2 = pw(t, 4), pw(y, 2)
ct = sum(1 for g in G if C.same(mul(g, t4), mul(t4, g)))
cy = sum(1 for g in G if C.same(mul(g, y2), mul(y2, g)))
assert (ct, cy) == (128, 32), (ct, cy)
assert 128 * 256 > 32 * 768
print(f"N=128: |G|=256, |C_G(t^4)|={ct}, |C_G(y^2)|={cy}, and 128*256/768 > 32")
print("ALL_CLAIMS_VERIFIED")
