"""Generate Paper60/OpusFour/Ramified<N>.lean for index-two Table 1 rows at levels N = 2^a q.

Run from lean/ with `python3 -B certificates/opusfour/ramified.py N` for N in {28, 40, 44}. The
output is a port of `Paper60/Table1Row21/Genus.lean` (level 48 = 2^4 · 3) with the 3-adic
coprimality condition replaced by the q-adic one, followed by the genus of X₀(N) and the
forgetful map X_Δ(N) → X₀(N), as in `X0Batch/Ramified60.lean`.

The cusp generator of Γ₀(N) at γ∞ has lower-right entry 1 + w a c with N ∣ w c². The Python check
below computes, over all residues (a, c) with gcd(a, c, N) = 1, the set RAM of gcd(N, c) for which
this entry is not in Δ, and checks that its square always is (Lean repeats the check by
evaluation). The counts of cusps, the index and the genus are then fixed by the formulas
`#cusps = 2 · (#unramified classes) + #RAM classes` and `12 g + 6 · #cusps = 12 + 2 ψ(N)`.
"""
from math import gcd
from pathlib import Path
import sys

# Numbers inserted into the ported text are written with protected digits, so that the
# replacement of the level 48 by N cannot touch them (e.g. the cusp count 48 at level 150).
PROT = "".join(chr(0x1D7CE + k) for k in range(10))
UNZ = str.maketrans(PROT, "0123456789")


def Z(v):
    return str(v).translate(str.maketrans("0123456789", PROT))


# `ramified.py N` for a Table 1 row at level N, `ramified.py t2:ROW` for Table 2, row ROW.
TABLE = 2 if sys.argv[1].startswith("t2:") else 1
CONFIG2 = {
    # Table 2 row: (level, the generators besides -1, bounds for their exponents, odd primes)
    13: (150, (11, 1), (10, 1), [3, 5]),
    2: (75, (4, 1), (10, 1), [3, 5]),
    9: (125, (4, 1), (50, 1), [5]),
    17: (175, (4, 1), (30, 1), [5, 7]),
    # cusp-unramified covers of degree d > 2: (level, generators, bounds, odd primes, d)
    5: (98, (13, 1), (14, 1), [7], 3),
    14: (150, (29, 1), (10, 1), [3, 5], 4),
    15: (162, (17, 1), (18, 1), [3], 3),
    18: (175, (6, 1), (10, 1), [5, 7], 6),
    19: (175, (11, 1), (15, 1), [5, 7], 4),
    20: (175, (34, 1), (10, 1), [5, 7], 12),
    26: (200, (19, 1), (10, 1), [5], 4),
    24: (200, (9, 11), (10, 10), [5]),
}
# Table 1 rows at a level with two rows of Table 1 are selected by `t1:ROW`.
CONFIG1 = {
    1: (24, (17, 7), (2, 2), [3]),
    2: (24, (23, 5), (2, 2), [3]),
}
if TABLE == 2:
    ROW2 = int(sys.argv[1][3:])
    N = CONFIG2[ROW2][0]
elif sys.argv[1].startswith("t1:"):
    ROW1 = int(sys.argv[1][3:])
    N = CONFIG1[ROW1][0]
else:
    N = int(sys.argv[1])
CONFIG = {
    # N: (zero-based Table 1 row, the generators besides -1, bounds for their exponents,
    #     odd primes dividing N)
    40: (15, (37, 31), (4, 2), [5]),
    28: (7, (19, 1), (6, 1), [7]),
    44: (19, (7, 1), (10, 1), [11]),
    56: (28, (31, 29), (6, 2), [7]),
    120: (38, (7, 71, 61), (4, 2, 2), [3, 5]),
    26: (4, (17, 1), (6, 1), [13]),
    42: (18, (5, 1), (6, 1), [3, 7]),
}
DEG = 2
if TABLE == 2 and len(CONFIG2[int(sys.argv[1][3:])]) > 4:
    DEG = CONFIG2[int(sys.argv[1][3:])][4]
IDXW = {2: "two", 3: "three", 4: "four", 6: "six", 12: "twelve"}[DEG]
if TABLE == 2:
    ROW, GS, BS, ODD = (ROW2,) + CONFIG2[ROW2][1:4]
    DEG = CONFIG2[ROW2][4] if len(CONFIG2[ROW2]) > 4 else 2
elif sys.argv[1].startswith("t1:"):
    ROW, GS, BS, ODD = (ROW1,) + CONFIG1[ROW1][1:]
else:
    ROW, GS, BS, ODD = CONFIG[N]
V, W = GS[0], GS[1]
JB, KB = BS[0], BS[1]
assert ODD == sorted({p for p in range(3, N + 1) if N % p == 0 and all(p % r for r in range(2, p))})
assert len(ODD) == 1 or (len(ODD) == 2 and (ODD[0] == 3 or N % 2))
# The template has a 2-adic and a 3-adic coprimality condition. For odd N the 2-adic slot takes the
# first odd prime, and the 3-adic slot the second one (or is removed).
SLOTA = ODD[0] if N % 2 else 2
REST = ODD[1:] if N % 2 else ODD
Q = REST[0] if REST else None
Q2 = REST[1] if len(REST) > 1 else None

units = [u for u in range(N) if gcd(u, N) == 1]
S = {1}
for g, bound in zip(GS, BS):
    S = {x * pow(g, j, N) % N for x in S for j in range(bound)}
if TABLE == 2:
    S = S | {N - x for x in S}
S = sorted(S)
gen = {1}
while True:
    new = {x * y % N for x in gen for y in [N - 1] + list(GS)} | gen
    if new == gen:
        break
    gen = new
assert sorted(gen) == S and N - 1 in S and DEG * len(S) == len(units)
RAM = set()
for c in range(N):
    for a in range(N):
        if gcd(gcd(a, c), N) != 1:
            continue
        r = (1 + (N // gcd(N, c * c)) * a * c) % N
        assert r * r % N in S
        if r not in S:
            RAM.add(gcd(N, c))
RAM = sorted(RAM)
for c in range(N):
    for a in range(N):
        if gcd(gcd(a, c), N) == 1:
            r = (1 + (N // gcd(N, c * c)) * a * c) % N
            assert (r in S) == (gcd(N, c) not in RAM)


def totient(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


divs = [d for d in range(1, N + 1) if N % d == 0]
cls = {d: totient(gcd(d, N // d)) for d in divs}
base_cusps = sum(cls.values())
ram_classes = sum(cls[d] for d in RAM)
cusps = 2 * (base_cusps - ram_classes) + ram_classes
if DEG > 2:
    assert not RAM
    cusps = DEG * base_cusps
psi = N
for p in range(2, N + 1):
    if N % p == 0 and all(p % r for r in range(2, p)):
        psi = psi * (p + 1) // p
index = DEG * psi
assert (12 + index - 6 * cusps) % 12 == 0
genus = (12 + index - 6 * cusps) // 12
# elliptic points of Γ₀(N): solutions of x² + 1 = 0 and x² − x + 1 = 0 modulo N
e2 = sum(1 for x in range(N) if (x * x + 1) % N == 0)
e3 = sum(1 for x in range(N) if (x * x - x + 1) % N == 0)
# Γ_Δ(N) has none: the template checks that no d ∈ Δ satisfies d² = −1 or d² + d + 1 = 0
assert not any((d * d + 1) % N == 0 or (d * d + d + 1) % N == 0 for d in S)
assert (12 + psi - 3 * e2 - 4 * e3 - 6 * base_cusps) % 12 == 0
g0 = (12 + psi - 3 * e2 - 4 * e3 - 6 * base_cusps) // 12
ramdeg = 2 * genus - 2 - DEG * (2 * g0 - 2)
print(f"N={N} row={ROW} S={S} RAM={RAM} cusps={cusps} index={index} genus={genus} g0={g0} ram={ramdeg}")

s = Path("Paper60/Table1Row21/Genus.lean").read_text(encoding="utf-8")


def rep(old, new, count=1):
    global s
    n = s.count(old)
    assert n == count, (old, n)
    s = s.replace(old, new)


Sstr = "{" + ", ".join(map(str, S)) + "}"
RAMstr = "{" + ", ".join(map(str, RAM)) + "}"
NAME = (("Ramified" if ramdeg else "Unramified") + str(N) if TABLE == 1 else f"Table2Row{ROW}")
if sys.argv[1].startswith("t1:"):
    NAME = f"Table1Row{ROW}Genus"
if RAM:
    TITLE = "the ramified double cover"
    STAB = f"""By a finite check this lies in `Δ` unless `gcd({Z(N)}, c) ∈ {Z(RAMstr)}`; its square
  always does. So the {Z(base_cusps - ram_classes)} unramified cusps of `X₀({Z(N)})` have two preimages
  each, and the {Z(ram_classes)} cusps with `gcd({Z(N)}, c) ∈ {Z(RAMstr)}` one each, of ramification index
  two."""
else:
    TITLE = "the double cover"
    STAB = f"""By a finite check this always lies in `Δ`, so each of the {Z(base_cusps)} cusps of
  `X₀({Z(N)})` has two preimages."""
    if DEG > 2:
        TITLE = f"the unramified cover of degree {IDXW}"
        STAB = STAB.replace("has two preimages", f"has {IDXW} preimages")
if e2 or e3:
    STAB += f"""
* `X₀({Z(N)})` has {Z(e2)} elliptic points of order two and {Z(e3)} of order three, and `Γ_Δ({Z(N)})` has none,
  so the cover is ramified over them."""
    TITLE = "the double cover"
GDOC = ", ".join(str(g) for g in GS if g != 1)
a = s.index("/-! # Table 1, row 21")
b = s.index("namespace Paper60.Table1Row21.L48")
s = s[:a] + f'''/-! # Table {Z(TABLE)}, row {Z(ROW)} (zero based): {TITLE} `X_Δ({Z(N)}) → X₀({Z(N)})`

Generated by certificates/opusfour/ramified.py from `Table1Row21/Genus.lean`.
`Δ = ⟨−1, {Z(GDOC)}⟩ = {Z(Sstr)}` has index {IDXW} in `(ℤ/{Z(N)})ˣ`.

* `Γ_Δ({Z(N)})` has index `{Z(DEG)} · ψ({Z(N)}) = {Z(index)}` and no elliptic points.
* The stabilizer of the cusp `γ ∞` of `Γ₀({Z(N)})` is generated by a matrix with lower-right entry
  `1 + w a c`. {STAB}
* So `X_Δ({Z(N)})` has `{Z(cusps)}` cusps and `12 g + 6 · {Z(cusps)} = 12 + {Z(index)}`, `g = {Z(genus)}`.
  `X₀({Z(N)})` has genus {Z(g0)}, and the forgetful map has degree {IDXW} and ramification degree
  `2 · {Z(genus)} − 2 − {Z(DEG)} (2 · {Z(g0)} − 2) = {Z(ramdeg)}`. -/

''' + s[b:]
rep("namespace Paper60.Table1Row21.L48", f"namespace Paper60.OpusFour.{NAME}")
rep("end Paper60.Table1Row21.L48", f"end Paper60.OpusFour.{NAME}")
s = s.replace("Paper60.Table1Row21.L48.", f"Paper60.OpusFour.{NAME}.")
rep("(NormalizerLean.Table1.entries 21)", f"(NormalizerLean.Table{Z(TABLE)}.entries {Z(ROW)})", 3)
rep("/-- The subgroup of Table 1, row 21. -/", f"/-- The subgroup of Table {Z(TABLE)}, row {Z(ROW)}. -/")
rep("(NormalizerLean.Table1.indices 21)", f"(NormalizerLean.Table{Z(TABLE)}.indices {Z(ROW)})")
if TABLE == 2:
    # `Table2.delta a b = ⟨−1⟩ ⊔ ⟨a⟩ ⊔ ⟨b⟩` has one generator fewer than `Table1.delta`
    rep("""  change NormalizerLean.Table1.delta _ _ _ ≤ _
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>""", """  change NormalizerLean.Table2.delta _ _ ≤ _
  refine sup_le (sup_le ?_ ?_) ?_ <;>""")
    a = s.index("theorem mem_Da_of")
    b = s.index("theorem mem_Da_iff")
    s = s[:a] + f"""theorem mem_Da_of {{u : (ZMod 48)ˣ}} (hu : (u : ZMod 48) ∈ S) : u ∈ Da := by
  let v : (ZMod 48)ˣ := (NormalizerLean.Table2.entries {Z(ROW)}).unit₁
  let w : (ZMod 48)ˣ := (NormalizerLean.Table2.entries {Z(ROW)}).unit₂
  have hm : Subgroup.zpowers (-1 : (ZMod 48)ˣ) ≤ Da := le_trans le_sup_left le_sup_left
  have hv : Subgroup.zpowers v ≤ Da := le_trans le_sup_right le_sup_left
  have hw : Subgroup.zpowers w ≤ Da := le_sup_right
  have h19 : (v : ZMod 48) = {Z(V)} := by
    decide +kernel
  have h47 : (w : ZMod 48) = {Z(W)} := by
    decide +kernel
  have check : ∀ x ∈ S, ∃ i, i < 2 ∧ ∃ j, j < {Z(JB)} ∧ ∃ k, k < {Z(KB)} ∧
      (-1 : ZMod 48) ^ i * ({Z(V)} : ZMod 48) ^ j * ({Z(W)} : ZMod 48) ^ k = x := by
    decide +kernel
  obtain ⟨i, -, j, -, k, -, hijk⟩ := check _ hu
  have hu' : u = (-1) ^ i * v ^ j * w ^ k :=
    Units.ext (by
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, h19, h47, Units.val_neg, Units.val_one, hijk])
  rw [hu']
  exact Da.mul_mem (Da.mul_mem (hm (Subgroup.npow_mem_zpowers _ i))
    (hv (Subgroup.npow_mem_zpowers _ j))) (hw (Subgroup.npow_mem_zpowers _ k))

""" + s[b:]
rep("{1, 5, 19, 23, 25, 29, 43, 47}", Sstr)
if TABLE == 1:
    rep("have h19 : (v : ZMod 48) = 19", f"have h19 : (v : ZMod 48) = {Z(V)}")
    rep("have h47 : (w : ZMod 48) = 47", f"have h47 : (w : ZMod 48) = {Z(W)}")
    rep("∃ j, j < 4 ∧ ∃ k, k < 2 ∧\n      (19 : ZMod 48) ^ j * (47 : ZMod 48) ^ k = x",
        f"∃ j, j < {Z(JB)} ∧ ∃ k, k < {Z(KB)} ∧\n      ({Z(V)} : ZMod 48) ^ j * ({Z(W)} : ZMod 48) ^ k = x")
if len(GS) == 3:
    Z3, LB = GS[2], BS[2]
    rep("  have hw : Subgroup.zpowers w ≤ Da := le_trans le_sup_right le_sup_left\n",
        "  have hw : Subgroup.zpowers w ≤ Da := le_trans le_sup_right le_sup_left\n"
        f"  let z : (ZMod 48)ˣ := (NormalizerLean.Table1.entries {Z(ROW)}).unit₃\n"
        "  have hz : Subgroup.zpowers z ≤ Da := le_sup_right\n")
    rep("  have check : ∀ x ∈ S, ∃ j",
        f"  have h61 : (z : ZMod 48) = {Z(Z3)} := by\n    decide +kernel\n  have check : ∀ x ∈ S, ∃ j")
    rep(f"∃ k, k < {Z(KB)} ∧\n      ({Z(V)} : ZMod 48) ^ j * ({Z(W)} : ZMod 48) ^ k = x",
        f"∃ k, k < {Z(KB)} ∧ ∃ l, l < {Z(LB)} ∧\n      ({Z(V)} : ZMod 48) ^ j * ({Z(W)} : ZMod 48) ^ k * ({Z(Z3)} : ZMod 48) ^ l = x")
    rep('''  obtain ⟨j, -, k, -, hjk⟩ := check _ hu
  have hu' : u = v ^ j * w ^ k :=
    Units.ext (by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, h19, h47, hjk])
  rw [hu']
  exact Da.mul_mem (hv (Subgroup.npow_mem_zpowers _ j)) (hw (Subgroup.npow_mem_zpowers _ k))''',
        '''  obtain ⟨j, -, k, -, l, -, hjk⟩ := check _ hu
  have hu' : u = v ^ j * w ^ k * z ^ l :=
    Units.ext (by
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, h19, h47, h61, hjk])
  rw [hu']
  exact Da.mul_mem (Da.mul_mem (hv (Subgroup.npow_mem_zpowers _ j))
    (hw (Subgroup.npow_mem_zpowers _ k))) (hz (Subgroup.npow_mem_zpowers _ l))''')
rep("({4, 12} : Finset ℕ)", f"({Z(RAMstr)} : Finset ℕ)", s.count("({4, 12} : Finset ℕ)"))
rep("`gcd(48, c) ∈ {4, 12}`", f"`gcd(48, c) ∈ {Z(RAMstr)}`", s.count("`gcd(48, c) ∈ {4, 12}`"))
if Q is None:
    # a single prime: remove the 3-adic condition
    rep("""    ¬ ((ZMod.castHom (by norm_num : 3 ∣ 48) (ZMod 3) a = 0) ∧
      ZMod.castHom (by norm_num : 3 ∣ 48) (ZMod 3) c = 0) →
""", "")
    rep("""  have h3 := congrArg (Int.cast : ℤ → ZMod 3) hdetZ
  push_cast at h2 h3""", """  push_cast at h2""")
    a = s.index("  have c3 : ¬")
    b = s.index("  have hchk := residue_check _ _ c2 c3")
    s = s[:a] + s[b:]
    rep("  have hchk := residue_check _ _ c2 c3", "  have hchk := residue_check _ _ c2")
elif Q != 3:
    # the q-adic coprimality condition replaces the 3-adic one
    rep("(by norm_num : 3 ∣ 48) (ZMod 3)", f"(by norm_num : {Z(Q)} ∣ 48) (ZMod {Z(Q)})", 4)
    rep("have h3 := congrArg (Int.cast : ℤ → ZMod 3) hdetZ", f"have h3 := congrArg (Int.cast : ℤ → ZMod {Z(Q)}) hdetZ")
    rep('''    rw [ha, hc] at h3
    simp at h3''', '''    rw [ha, hc] at h3
    simp only [zero_mul, mul_zero, sub_zero] at h3
    exact absurd h3 (by decide)''')
elif Q2 is not None:
    # keep the 3-adic condition and add the q-adic one for the second odd prime q, as in
    # `X0Batch/ramified60.py`
    rep('''    ¬ ((ZMod.castHom (by norm_num : 3 ∣ 48) (ZMod 3) a = 0) ∧
      ZMod.castHom (by norm_num : 3 ∣ 48) (ZMod 3) c = 0) →
''', f'''    ¬ ((ZMod.castHom (by norm_num : 3 ∣ 48) (ZMod 3) a = 0) ∧
      ZMod.castHom (by norm_num : 3 ∣ 48) (ZMod 3) c = 0) →
    ¬ ((ZMod.castHom (by norm_num : {Z(Q2)} ∣ 48) (ZMod {Z(Q2)}) a = 0) ∧
      ZMod.castHom (by norm_num : {Z(Q2)} ∣ 48) (ZMod {Z(Q2)}) c = 0) →
''')
    rep('''  have h3 := congrArg (Int.cast : ℤ → ZMod 3) hdetZ
  push_cast at h2 h3''', f'''  have h3 := congrArg (Int.cast : ℤ → ZMod 3) hdetZ
  have hq2 := congrArg (Int.cast : ℤ → ZMod {Z(Q2)}) hdetZ
  push_cast at h2 h3 hq2''')
    rep('''    rw [ha, hc] at h3
    simp at h3
  have hchk := residue_check _ _ c2 c3''', f'''    rw [ha, hc] at h3
    simp at h3
  have cq2 : ¬ ((ZMod.castHom (by norm_num : {Z(Q2)} ∣ 48) (ZMod {Z(Q2)}) ((γ 0 0 : ℤ) : ZMod 48) = 0) ∧
      ZMod.castHom (by norm_num : {Z(Q2)} ∣ 48) (ZMod {Z(Q2)}) ((γ 1 0 : ℤ) : ZMod 48) = 0) := by
    rintro ⟨ha, hc⟩
    rw [map_intCast] at ha hc
    rw [ha, hc] at hq2
    simp only [zero_mul, mul_zero, sub_zero] at hq2
    exact absurd hq2 (by decide)
  have hchk := residue_check _ _ c2 c3 cq2''')
if DEG > 2:
    rep("theorem Da_index : Da.index = 2 :=", f"theorem Da_index : Da.index = {Z(DEG)} :=")
    rep("theorem relIndex_H : H.relIndex (Gamma0 48) = 2 := by",
        f"theorem relIndex_H : H.relIndex (Gamma0 48) = {Z(DEG)} := by")
    rep("theorem projectiveRelIndex : HR.relIndex GR = 2 := by",
        f"theorem projectiveRelIndex : HR.relIndex GR = {Z(DEG)} := by")
    rep("private theorem card_quotient : Nat.card (GR ⧸ HR.subgroupOf GR) = 2 := by",
        f"private theorem card_quotient : Nat.card (GR ⧸ HR.subgroupOf GR) = {Z(DEG)} := by")
    rep("""      Subgroup.cuspOrbitMap cover_le D = (Gamma0 48).cuspOrbitOfSL2Z γ} = 2 := by
  let x""", f"""      Subgroup.cuspOrbitMap cover_le D = (Gamma0 48).cuspOrbitOfSL2Z γ}} = {Z(DEG)} := by
  let x""")
    a = s.index("/-- Over a ramified cusp of `X₀(48)`")
    b = s.index("/-- The number of cusps of `X₀(48)` whose label lies in a set `P` of divisors. -/")
    s = s[:a] + f"""theorem cuspFiber_card (C : GR.CuspOrbit) :
    Nat.card {{D : HR.CuspOrbit // Subgroup.cuspOrbitMap cover_le D = C}} = {Z(DEG)} := by
  obtain ⟨γ, rfl⟩ := (Gamma0 48).cuspOrbitOfSL2Z_surjective C
  exact cuspFiber_card_of_not_ramified γ (by unfold ramified; simp)

""" + s[b:]
if N % 2:
    rep("(by norm_num : 2 ∣ 48) (ZMod 2)", f"(by norm_num : {Z(SLOTA)} ∣ 48) (ZMod {Z(SLOTA)})", 4)
    rep("have h2 := congrArg (Int.cast : ℤ → ZMod 2) hdetZ",
        f"have h2 := congrArg (Int.cast : ℤ → ZMod {Z(SLOTA)}) hdetZ")
    rep("""    rw [ha, hc] at h2
    simp at h2""", """    rw [ha, hc] at h2
    simp only [zero_mul, mul_zero, sub_zero] at h2
    exact absurd h2 (by decide)""")
rep("theorem H_index : H.index = 192 := by", f"theorem H_index : H.index = {Z(index)} := by")
rep("6 * Nat.card HR.CuspOrbit = 12 + 192 at heq", f"6 * Nat.card HR.CuspOrbit = 12 + {Z(index)} at heq")
rep('''/-- **`X_Δ(48)` has genus 7.** -/
theorem genus_H : Analytic.genus H = 7 := by''', f'''/-- **`X_Δ(48)` has genus {Z(genus)}.** -/
theorem genus_H : Analytic.genus H = {Z(genus)} := by''')
rep('''theorem ramified_card :
    Nat.card {C : GR.CuspOrbit // ((gamma0CuspOrbitEquiv 48 C).1 : ℕ) ∈ ''' + f"({Z(RAMstr)} : Finset ℕ)" + '''} =
      4 := by''', '''theorem ramified_card :
    Nat.card {C : GR.CuspOrbit // ((gamma0CuspOrbitEquiv 48 C).1 : ℕ) ∈ ''' + f"({Z(RAMstr)} : Finset ℕ)" + f'''}} =
      {Z(ram_classes)} := by''')
rep("theorem cusps : Nat.card HR.CuspOrbit = 20 := by", f"theorem cusps : Nat.card HR.CuspOrbit = {Z(cusps)} := by")
rep("""(fun C : GR.CuspOrbit ↦ ((gamma0CuspOrbitEquiv 48 C).1 : ℕ) ∈ """ + f"({Z(RAMstr)} : Finset ℕ)" + """)).card =
      4 := by""", """(fun C : GR.CuspOrbit ↦ ((gamma0CuspOrbitEquiv 48 C).1 : ℕ) ∈ """ + f"({Z(RAMstr)} : Finset ℕ)" + f""")).card =
      {Z(ram_classes)} := by""")
if DEG > 2:
    a = s.index(f"theorem cusps : Nat.card HR.CuspOrbit = {Z(cusps)} := by")
    b = s.rindex("/--", 0, s.index("theorem genus_H : Analytic.genus H ="))
    s = s[:a] + f"""theorem cusps : Nat.card HR.CuspOrbit = {Z(cusps)} := by
  classical
  let _ := Fintype.ofFinite GR.CuspOrbit
  let _ (C : GR.CuspOrbit) := Subgroup.finite_fiber_cuspOrbitMap cover_le C
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Subgroup.cuspOrbitMap cover_le)),
    Nat.card_sigma]
  simp_rw [cuspFiber_card]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    L48.gamma0_cusps]

""" + s[b:]
if index > 300:
    # large literals make `omega` unfold the relative index; name it first, as in covers.py
    rep("""  rw [hg, hh] at hm
  omega""", """  rw [hg, hh] at hm
  generalize HR.relIndex GR = r at hm ⊢
  omega""")
lam = 1
while any(pow(u, lam, N) != 1 for u in units):
    lam += 1
rep("have h4 : ∀ x ∈ S, x ^ 4 = 1 := by decide +kernel", f"have h4 : ∀ x ∈ S, x ^ {Z(lam)} = 1 := by decide +kernel")
rep("Units.ofPowEqOne _ 4 (h4 _ h1)", f"Units.ofPowEqOne _ {Z(lam)} (h4 _ h1)")
rep("L48.gamma0_index", f"gamma0_index{Z(N)}", s.count("L48.gamma0_index"))
rep("L48.gamma0_cusps", f"gamma0_cusps{Z(N)}", s.count("L48.gamma0_cusps"))
s = s.replace("48", str(N)).translate(UNZ)
s = s.replace(f"L{N}.trace_conj", "L48.trace_conj")
primes = sorted({p for p in range(2, N + 1) if N % p == 0 and all(p % r for r in range(2, p))})
a = s.index("theorem H_le")
s = s[:a] + f'''theorem gamma0_index{N} : (Gamma0 {N}).index = {psi} := by
  have h := Gamma0_index_mul_prod_primeFactors (N := {N})
  have hp : ({N} : ℕ).primeFactors = {{{", ".join(map(str, primes))}}} := by decide +kernel
  rw [hp] at h
  simp at h
  omega

theorem gamma0_cusps{N} : Nat.card ((Gamma0 {N}).map sl2zToPSL2R).CuspOrbit = {base_cusps} := by
  rw [card_cuspOrbit_Gamma0]
  decide +kernel

''' + s[a:]
open_end = s.index(f"end Paper60.OpusFour.{NAME}")
s = s[:open_end] + f'''/-! ### The base `X₀({N})` and the forgetful map -/

/-- **`X₀({N})` has genus {g0}.** -/
theorem base_genus : Analytic.genus (gammaDelta {N} ⊤) = {g0} := by
  apply Paper60.X0Batch.genus_of_checks {N} {g0} {psi} {e2} {e3} {base_cusps} gamma0_index{N}
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · decide +kernel
  · decide

theorem Da_le_top : Da ≤ ⊤ := le_top

open TauCeti.RiemannSurface Paper60.Analytic Paper60.ClaudeWork.DescentModular

/-- **The forgetful map `X_Δ({N}) → X₀({N})` has degree {IDXW} and ramification degree {ramdeg}.** -/
theorem cover : degree (forget Da_le_top) = {DEG} ∧
    ramificationDegree (forget Da_le_top) = {ramdeg} := by
  let := isFiniteRelIndex Da_le_top
  have hr : (projectiveGroup (gammaDelta {N} Da)).relIndex
      (projectiveGroup (gammaDelta {N} ⊤)) = {DEG} := by
    have hm := Subgroup.relIndex_mul_relIndex (projectiveGroup (gammaDelta {N} Da))
      (projectiveGroup (gammaDelta {N} ⊤)) psl2zToPSL2R.range
      (projectiveGroup_mono Da_le_top)
      (gammaDelta {N} ⊤).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    rw [SectionEight.DiamondCovers.projective_index {N} ⊤ (Subgroup.mem_top _),
      SectionEight.DiamondCovers.projective_index {N} Da neg_one_mem_Da, Da_index,
      Subgroup.index_top, one_mul] at hm
    exact Nat.eq_of_mul_eq_mul_right Subgroup.index_pos hm
  have hdeg : degree (forget Da_le_top) = {DEG} := by
    rw [show ⇑(forget Da_le_top) =
      Subgroup.compactifiedQuotientMap (projectiveGroup_mono Da_le_top) from rfl,
      Subgroup.degree_compactifiedQuotientMap]
    exact hr
  refine ⟨hdeg, ?_⟩
  have hRH := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    (projectiveGroup_mono Da_le_top) (gammaDelta {N} ⊤).isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus (gammaDelta {N} Da) : ℤ) - 2 =
    ((projectiveGroup (gammaDelta {N} Da)).relIndex
      (projectiveGroup (gammaDelta {N} ⊤)) : ℤ) *
      (2 * (Analytic.genus (gammaDelta {N} ⊤) : ℤ) - 2) +
        ramificationDegree (forget Da_le_top) at hRH
  rw [hr, genus_H, base_genus] at hRH
  omega

''' + s[open_end:]
s = s.replace(f"import Paper60.AutomorphismLiftingWork.L{N}Genus",
              "import Paper60.AutomorphismLiftingWork.L48Genus\nimport Paper60.X0Batch.Starter\n"
              "import Paper60.SectionEight.DiamondCovers" +
              ("\nimport NormalizerDelta.Table2" if TABLE == 2 else ""))
s = s.replace(f"#print axioms Paper60.OpusFour.{NAME}.genus_H",
              f"#print axioms Paper60.OpusFour.{NAME}.genus_H\n"
              f"#print axioms Paper60.OpusFour.{NAME}.base_genus\n"
              f"#print axioms Paper60.OpusFour.{NAME}.cover")
assert "Table1Row21" not in s.split("-/", 1)[1].replace("Table1Row21/Genus.lean", "")
if len(S) > 50:
    # large residue literals exceed the default recursion depth of the elaborator
    s = s.replace(f"namespace Paper60.OpusFour.{NAME}\n",
                  f"set_option maxRecDepth 10000\n\nnamespace Paper60.OpusFour.{NAME}\n", 1)
Path(f"Paper60/OpusFour/{NAME}.lean").write_text(s, encoding="utf-8")
print("ok")
