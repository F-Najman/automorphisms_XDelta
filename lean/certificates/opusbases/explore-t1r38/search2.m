// Which finite groups G ⊇ M (M = modular group of X_0(120), order 32, SmallGroup(32,46))
// admit a faithful action on a genus-17 curve whose restriction to M has the canonical
// character chi of X_0(120)?  Necessary conditions tested for each embedding M -> G:
//  (1) chi extends to a character psi of G (degree 17);
//  (2) Lefschetz: F(g) = 2 - 2 Re psi(g) is a non-negative integer for g <> 1;
//  (3) Riemann-Hurwitz: h = (32 - sum_{g<>1} F(g) + 2|G|)/(2|G|) = <psi,1>, integer >= 0;
//  (4) cyclic stabilizers: Moebius inversion over cyclic subgroups gives E(C) >= 0 points with
//      stabilizer exactly C, divisible by [N_G(C):C].
// Also reported: |C_G(s2)| (<= 48 by descent to X_0(60)) and |N_G(V)|, V = <s2, z> (<= 32 by
// descent to X_0(30)), and whether N_G(M) = M.
// usage: magma -b orders:=96,160 search.m
SetColumns(0);
SetMemoryLimit(40*10^9);
if not assigned orders then orders := "96,160,288,480"; end if;
ords := [StringToInteger(s) : s in Split(orders, ",")];
if not assigned prog then prog := "search_progress.txt"; end if;
log := procedure(str) Write(prog, str); end procedure;
N := 120;
S := CuspForms(Gamma0(N), 2);
g := Dimension(S);
prec := 200;
B := [qExpansion(f, prec) : f in Basis(S)];
Mq := Matrix(Rationals(), [[Coefficient(f, n) : n in [1..prec-1]] : f in B]);
W3 := ChangeRing(AtkinLehnerOperator(S, 3), Rationals());
W5 := ChangeRing(AtkinLehnerOperator(S, 5), Rationals());
W8 := ChangeRing(AtkinLehnerOperator(S, 8), Rationals());
imgs := Matrix(Rationals(), [[(-1)^n * Coefficient(f, n) : n in [1..prec-1]] : f in B]);
T2 := Solution(Mq, imgs);
G0 := MatrixGroup<g, Rationals() | W3, W5, W8, T2>;
els := {@ x : x in G0 @};
gens0 := [G0 | W3, W5, W8, T2];
perm := func< y | Sym(#els) ! [Index(els, e * y) : e in els] >;
M := sub< Sym(#els) | [perm(x) : x in gens0] >;
assert #M eq 32;
trM := func< p | Integers() ! Trace(Matrix(els[Index(els, els[1]) ^ p])) >;
// careful: els[1] may not be the identity; find identity index
i1 := Index(els, G0 ! 1);
trM := func< p | Integers() ! Trace(Matrix(els[i1 ^ p])) >;
w3 := perm(G0!W3); w5 := perm(G0!W5); w8 := perm(G0!W8); s2 := perm(G0!T2);
z := (w8 * s2)^2;
V := sub< M | s2, z >;
assert #V eq 4 and IsNormal(M, V);
print "M built; traces:", {* trM(p) : p in M *};
// character of M
CTM := CharacterTable(M);
chi := CTM[1];  // placeholder
clM := Classes(M);
chi := CharacterRing(M) ! [trM(c[3]) : c in clM];
assert Degree(chi) eq 17;
printf "chi decomposition: %o\n", Decomposition(CTM, chi);
AM := AutomorphismGroup(M);
pAM, AMp := PermutationRepresentation(AM);
autsM := [a @@ pAM : a in AMp];
// trace-preserving automorphisms
Achi := [a : a in autsM | forall{c : c in clM | trM(a(c[3])) eq trM(c[3])}];
printf "|Aut M| = %o, trace-preserving: %o\n", #AM, #Achi; log(Sprintf("Aut M %o trace-preserving %o", #AM, #Achi));
printf "trace-preserving automorphisms all fix V: %o\n", forall{a : a in Achi | a(V) eq V};
printf "trace-preserving automorphisms all fix s2: %o, fix <s2>-class {s2,s2z}: %o\n",
  forall{a : a in Achi | a(s2) eq s2}, forall{a : a in Achi | a(s2) in {s2, s2*z}};
// Inertia classes of the six branch points of X -> X/M (genus 0): <w15>, <w5 z>, <s2>, <w3 w8>,
// <w3 w5 w8>, <w3 w5 s2> (one M-orbit of fixed points each).  For each trace-preserving
// automorphism a: how many of the six M-conjugacy classes of inertia elements does a fix?
inert := [w3*w5, w5*z, s2, w3*w8, w3*w5*w8, w3*w5*s2];
cl := func< x | {x^m : m in M} >;
fixcounts := {* #[1 : u in inert | a(u) in cl(u)] : a in Achi *};
printf "number of inertia classes fixed by trace-preserving automorphisms: %o\n", fixcounts;
log(Sprintf("inertia fix counts %o", fixcounts));
// how inner automorphisms count: Achi modulo Inn
perms := {* [[i : i in [1..6] | a(x) in cl(inert[i])][1] : x in inert] : a in Achi *};
printf "induced permutations of the six inertia classes (with multiplicity): %o\n", perms;
log(Sprintf("inertia perms %o", perms));
// orbits of Achi on genus-7 involutions
inv7 := [p : p in M | Order(p) eq 2 and trM(p) eq -3];
orb := {@ {a(s2) : a in Achi} @};
printf "Achi-orbit of s2: size %o; genus-7 involutions: %o\n", #orb[1], #inv7;
// --------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// Branch-data test (no character theory).  For a candidate G ⊇ H ≅ M, enumerate multisets of
// conjugacy classes of nontrivial cyclic subgroups C_1..C_r (point stabilizers over the branch
// points of X -> X/G, genus h = 0 because X/G is a quotient of X/M = P^1) with
//   32 = |G| (-2 + sum (1 - 1/|C_i|)),
// compute the fixed-point numbers F(g) = sum_i |C_G(g)| |g^G ∩ C_i| / |C_i| and compare them on H
// with the Lefschetz numbers of M: F(m) = 2 - 2 tr(m) (0, 8 or 16 for involutions, 0 for order 4).
// Also require: genus 17 recovered for every cyclic subgroup quotient (automatic from F) -- skipped.
FM := func< m | 2 - 2 * trM(m) >;
procedure rec(start, rem, chosen, ~out, contrib, need, wts, cyc, ncl)
  if rem eq 0 then
    F := [0 : k in [1..ncl]];
    for j in chosen do F := [F[k] + contrib[j][k] : k in [1..ncl]]; end for;
    if forall{a : a in need | F[a[1]] eq a[2]} then
      Append(~out, [cyc[j]`order : j in chosen]);
    end if;
    return;
  end if;
  for j in [start..#cyc] do
    if wts[j] le rem then rec(j, rem - wts[j], chosen cat [j], ~out, contrib, need, wts, cyc, ncl); end if;
  end for;
end procedure;
bdtest := function(G, H, vecF)
  // vecF[i] = required fixed-point number on the i-th class of H (by ClassMap(H))
  cyc := [c : c in CyclicSubgroups(G) | c`order gt 1];
  n := #G;
  cmG := ClassMap(G);
  clG := Classes(G);
  // contribution matrix: contrib[j][k] = fixed points of class k on G/C_j
  contrib := [];
  for c in cyc do
    C := c`subgroup;
    row := [0 : k in [1..#clG]];
    for x in C do
      if x ne Id(G) then row[cmG(x)] +:= 1; end if;
    end for;
    // fixed points of g (class k) on G/C = |C_G(g)| * |g^G ∩ C| / |C|
    row := [ (n div clG[k][2]) * row[k] div #C : k in [1..#clG]];
    Append(~contrib, row);
  end for;
  // H-classes -> G-classes
  cmH := ClassMap(H);
  hreps := [c[3] : c in Classes(H)];
  need := [<cmG(hreps[i]), vecF[i]> : i in [1..#hreps] | hreps[i] ne Id(H)];
  // consistency of need: same G-class must have same requirement
  for a in need do for b in need do if a[1] eq b[1] and a[2] ne b[2] then return []; end if; end for; end for;
  target := 2 * n + 32;  // sum over branch points of n (1 - 1/e) = 2n + 32 (h = 0)
  out := [];
  // DFS over multisets of indices into cyc (non-decreasing)
  wts := [n - n div c`order : c in cyc];
  rec(1, target, [], ~out, contrib, need, wts, cyc, #clG);
  return out;
end function;
for n in ords do
  nG := NumberOfSmallGroups(n);
  log(Sprintf("ORDER %o: %o groups", n, nG));
  ncand := 0; nsurv := 0;
  for id in [1..nG] do
    G := SmallGroup(n, id);
    if IsPrimePower(n) then
      Hs := [h`subgroup : h in Subgroups(G : OrderEqual := 32)];
    else
      P := SylowSubgroup(G, 2);
      if #P ne 32 then continue; end if;
      Hs := [P];
    end if;
    Hs := [H : H in Hs | IdentifyGroup(H) eq <32, 46>];
    if #Hs eq 0 then continue; end if;
    ncand +:= 1;
    for H in Hs do
      ok, phi0 := IsIsomorphic(M, H);
      AH := AutomorphismGroup(H);
      clH := Classes(H);
      cmH := ClassMap(H);
      cperm := func< a | Sym(#clH) ! [cmH(a(c[3])) : c in clH] >;
      CP := sub< Sym(#clH) | [cperm(AH.i) : i in [1..Ngens(AH)]] >;
      vec0 := [0 : c in clH];
      for x in M do vec0[cmH(phi0(x))] := FM(x); end for;
      seen := {};
      for pi in CP do
        vec := [0 : i in [1..#clH]];
        for i in [1..#clH] do vec[i^pi] := vec0[i]; end for;
        if vec in seen then continue; end if;
        Include(~seen, vec);
        res := bdtest(G, H, vec);
        if #res gt 0 then
          nsurv +:= 1;
          y7 := [y : y in H | Order(y) eq 2 and vec[cmH(y)] eq 8];
          cs := {* #Centralizer(G, y) : y in y7 *};
          str := Sprintf("SURVIVOR n %o id %o %o |N_G(H)| %o |C_G(8-fix invol)| %o branch data %o", n, id, GroupName(G), #Normalizer(G, H), cs, Set(res));
          print str; log(str);
        end if;
      end for;
    end for;
    log(Sprintf("  done id %o", id));
  end for;
  str := Sprintf("DONE ORDER %o: %o groups with a subgroup ~ M, %o surviving embeddings", n, ncand, nsurv);
  print str; log(str);
end for;
quit;
