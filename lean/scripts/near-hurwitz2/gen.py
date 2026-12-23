import re, sys, math
from math import gcd
TPL = open('/home/fnajman/automorphisms_XDelta_x20/lean/Paper60/NearHurwitzWork/L75Genus.lean').read()

def units(N): return [d for d in range(1,N) if gcd(d,N)==1]
def gen_group(N, gens):
    S={1}
    ch=True
    while ch:
        ch=False
        for s in list(S):
            for g in gens+[N-1]:
                t=s*g%N
                if t not in S: S.add(t); ch=True
    return sorted(S)
def carmichael(N):
    e=1
    for d in units(N):
        k=1;x=d
        while x!=1: x=x*d%N;k+=1
        e=e*k//gcd(e,k)
    return e
def order(d,N):
    k=1;x=d%N
    while x!=1: x=x*d%N;k+=1
    return k
def psi(N):
    r=N
    for p in set(f for f in range(2,N+1) if N%f==0 and all(f%q for q in range(2,f))):
        r=r*(p+1)//p
    return r
def primes(N): return sorted(p for p in range(2,N+1) if N%p==0 and all(p%q for q in range(2,p)))

def make(tag,row,N,u1,u2,u3,idx,g0cusps,m,genus,desc,cuspdesc,ncusps_override=None):
    S=gen_group(N,[u1,u2,u3])
    assert (len(units(N))//len(S))==idx
    # check generation by (-1)^i u1^j u2^k u3^l with periods
    p1,p2,p3=order(u1,N),order(u2,N),order(u3,N)
    gens=set()
    for i in range(2):
      for j in range(p1):
        for k in range(p2):
          for l in range(p3):
            gens.add(pow(N-1,i,N)*pow(u1,j,N)*pow(u2,k,N)*pow(u3,l,N)%N)
    assert sorted(gens)==S
    lam=carmichael(N); ps=psi(N); H=idx*ps; ncusps=idx*g0cusps if ncusps_override is None else ncusps_override
    assert 12*genus+6*ncusps==12+H, (12*genus+6*ncusps, 12+H)
    # cusp checks
    if ncusps_override is None:
      for a in range(N):
        for b in range(N):
            if a*b*b%N==0: assert m*a*b%N==0
      for x in range(N):
        if m*x%N==0: assert (1+x)%N in S
    for d in S:
        assert (-d*d)%N!=1 and ((-1-d)*d)%N!=1
    t=TPL
    Sstr=', '.join(map(str,S))
    # wrap S
    lines=[];cur='  {'
    for i,s in enumerate(S):
        piece=str(s)+(', ' if i<len(S)-1 else '}')
        if len(cur)+len(piece.rstrip())>100:
            lines.append(cur.rstrip()); cur='  '+piece
        else: cur+=piece
    lines.append(cur)
    Sblock='\n'.join(lines)
    t=t.replace("  {1, 14, 16, 29, 31, 44, 46, 59, 61, 74}", Sblock)
    # header
    hdr_old=t[:t.index('namespace Paper60.NearHurwitzWork.L75')]
    t=t[len(hdr_old):]
    imports="import Paper60.NextCountsWork.L21Genus\nimport Paper60.AutomorphismTables\nimport Paper60.Level63ModularIndex\n\n"
    hdr=imports+desc
    # mem_D_of generators
    old_check="""  have check : ∀ x ∈ S75, ∃ i, i < 2 ∧ ∃ j, j < 10 ∧ ∃ k, k < 1 ∧
      (-1 : ZMod 75) ^ i * (59 : ZMod 75) ^ j * (1 : ZMod 75) ^ k = x := by"""
    if u3==1:
        new_check=f"""  have check : ∀ x ∈ S75, ∃ i, i < 2 ∧ ∃ j, j < {p1} ∧ ∃ k, k < {p2} ∧
      (-1 : ZMod 75) ^ i * ({u1} : ZMod 75) ^ j * ({u2} : ZMod 75) ^ k = x := by"""
        t=t.replace(old_check,new_check)
        t=t.replace("have hv' : (v : ZMod 75) = 59","have hv' : (v : ZMod 75) = %d"%u1)
        t=t.replace("have hw' : (w : ZMod 75) = 1","have hw' : (w : ZMod 75) = %d"%u2)
    else:
        old_block=t[t.index("theorem mem_D75_of"):t.index("theorem mem_D75_iff")]
        new_block=f"""theorem mem_D75_of {{u : (ZMod 75)ˣ}} (hu : (u : ZMod 75) ∈ S75) : u ∈ D75 := by
  let v : (ZMod 75)ˣ := (NormalizerLean.Table1.entries {row}).unit₁
  let w : (ZMod 75)ˣ := (NormalizerLean.Table1.entries {row}).unit₂
  let z : (ZMod 75)ˣ := (NormalizerLean.Table1.entries {row}).unit₃
  have hm : Subgroup.zpowers (-1 : (ZMod 75)ˣ) ≤ D75 :=
    le_trans le_sup_left (le_trans le_sup_left le_sup_left)
  have hv : Subgroup.zpowers v ≤ D75 :=
    le_trans le_sup_right (le_trans le_sup_left le_sup_left)
  have hw : Subgroup.zpowers w ≤ D75 := le_trans le_sup_right le_sup_left
  have hz : Subgroup.zpowers z ≤ D75 := le_sup_right
  have hv' : (v : ZMod 75) = {u1} := by
    decide +kernel
  have hw' : (w : ZMod 75) = {u2} := by
    decide +kernel
  have hz' : (z : ZMod 75) = {u3} := by
    decide +kernel
  have check : ∀ x ∈ S75, ∃ i, i < 2 ∧ ∃ j, j < {p1} ∧ ∃ k, k < {p2} ∧ ∃ l, l < {p3} ∧
      (-1 : ZMod 75) ^ i * ({u1} : ZMod 75) ^ j * ({u2} : ZMod 75) ^ k * ({u3} : ZMod 75) ^ l = x := by
    decide +kernel
  obtain ⟨i, -, j, -, k, -, l, -, hijk⟩ := check _ hu
  have hu' : u = (-1) ^ i * v ^ j * w ^ k * z ^ l :=
    Units.ext (by
      rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hv', hw',
        hz', Units.val_neg, Units.val_one, hijk])
  rw [hu']
  exact D75.mul_mem (D75.mul_mem (D75.mul_mem (hm (Subgroup.npow_mem_zpowers _ i))
    (hv (Subgroup.npow_mem_zpowers _ j))) (hw (Subgroup.npow_mem_zpowers _ k)))
    (hz (Subgroup.npow_mem_zpowers _ l))

"""
        t=t.replace(old_block,new_block)
    t=t.replace("entries 36","entries %d"%row)
    t=t.replace("indices 36","indices %d"%row)
    t=t.replace("/-- The subgroup of Table 1, row 36. -/","/-- The subgroup of Table 1, row %d. -/"%row)
    t=t.replace("/-- The residues of `Δ`: the units `≡ ±1 mod 15`. -/","/-- The residues of `Δ`. -/")
    t=t.replace("D75_index : D75.index = 4","D75_index : D75.index = %d"%idx)
    t=t.replace("x ^ 20 = 1","x ^ %d = 1"%lam).replace("Units.ofPowEqOne _ 20","Units.ofPowEqOne _ %d"%lam)
    t=t.replace("relIndex_H : H.relIndex (Gamma0 75) = 4","relIndex_H : H.relIndex (Gamma0 75) = %d"%idx)
    t=t.replace("(Gamma0 75).index = 120","(Gamma0 75).index = %d"%ps)
    t=t.replace("primeFactors = {3, 5}","primeFactors = {%s}"%', '.join(map(str,primes(N))))
    t=t.replace("H.index = 480","H.index = %d"%H)
    t=t.replace("CuspOrbit = 12 := by","CuspOrbit = %d := by"%g0cusps)
    t=t.replace("HR.relIndex GR = 4","HR.relIndex GR = %d"%idx)
    t=t.replace("(by norm_num : 0 < 120)","(by norm_num : 0 < %d)"%ps)
    # cusp doc + check
    i0=t.index("/-- The image of a cusp generator"); i1=t.index("theorem cuspGenerator_mem")
    t=t[:i0]+cuspdesc+t[i1:]
    t=t.replace("a * b ^ 2 = 0 → 5 * (a * b) = 0","a * b ^ 2 = 0 → %d * (a * b) = 0"%m)
    t=t.replace("∀ x : ZMod 75, 5 * x = 0 → 1 + x ∈ S75","∀ x : ZMod 75, %d * x = 0 → 1 + x ∈ S75"%m)
    t=t.replace("CuspOrbit // Subgroup.cuspOrbitMap cover_le D = C} = 4","CuspOrbit // Subgroup.cuspOrbitMap cover_le D = C} = %d"%idx)
    t=t.replace("Nat.card HR.CuspOrbit = 48","Nat.card HR.CuspOrbit = %d"%ncusps)
    t=t.replace("/-- **`X_Δ(75)` has genus 17.** -/","/-- **`X_Δ(75)` has genus %d.** -/"%genus)
    t=t.replace("Analytic.genus H = 17","Analytic.genus H = %d"%genus)
    t=t.replace("12 + 480 at heq","12 + %d at heq"%H)
    t=t.replace("/-- An element of `SL₂(ℤ)` whose image lies in `Γ_Δ(75)` (projectively) lies in `Γ_Δ(75)`. -/",
                "/-- An element of `SL₂(ℤ)` whose image lies in `Γ_Δ(75)` (projectively) lies in it. -/")
    # rename 75 tokens
    t=t.replace("S75","S"+tag).replace("D75","D"+tag).replace("L75","L"+tag)
    t=t.replace("NearHurwitzWork.L"+tag,"NearHurwitzWork.L"+tag)
    t=re.sub(r'\b75\b',str(N),t)
    # but L21 references must stay
    return hdr+t, dict(S=S,lam=lam,psi=ps,H=H,ncusps=ncusps,p=(p1,p2,p3))

if __name__=='__main__':
    pass
