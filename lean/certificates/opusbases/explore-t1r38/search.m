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
solve := function(rest, target, i, cur)
  // all non-negative integer vectors a (length #rest - i + 1) with cur + sum a_j rest_j = target
  if i gt #rest then
    return cur eq target select [[Integers() | ]] else [];
  end if;
  res := [];
  a := 0;
  while true do
    v := [cur[j] + a * rest[i][j] : j in [1..#cur]];
    if exists{j : j in [1..#v] | v[j] gt target[j]} then break; end if;
    for t in $$(rest, target, i + 1, v) do Append(~res, [a] cat t); end for;
    if forall{j : j in [1..#rest[i]] | rest[i][j] eq 0} then break; end if;
    a +:= 1;
  end while;
  return res;
end function;
prep := function(G)
  CT := CharacterTable(G);
  clG := Classes(G);
  cyc := [c : c in CyclicSubgroups(G) | c`order gt 1];
  Sort(~cyc, func< a, b | b`order - a`order >);
  cls := ClassMap(G);
  gens := [[x : x in c`subgroup | Order(x) eq c`order][1] : c in cyc];
  cidx := [cls(x) : x in gens];
  idx := [#Normalizer(G, c`subgroup) div c`order : c in cyc];
  // ncon[i][j] = number of conjugates of cyc[j] containing cyc[i]
  ncon := [[0 : j in [1..#cyc]] : i in [1..#cyc]];
  for j in [1..#cyc] do
    D := cyc[j]`subgroup;
    conjs := [D^t : t in Transversal(G, Normalizer(G, D))];
    for i in [1..#cyc] do
      if cyc[j]`order gt cyc[i]`order and cyc[j]`order mod cyc[i]`order eq 0 then
        C := cyc[i]`subgroup;
        ncon[i][j] := #[1 : E in conjs | C subset E];
      end if;
    end for;
  end for;
  return <CT, clG, cyc, cidx, idx, ncon>;
end function;
test := function(G, D, H, chiH)
  CT, clG, cyc, cidx, idx, ncon := Explode(D);
  out := [];
  CTH := CharacterTable(H);
  target := [Integers() ! x : x in Decomposition(CTH, chiH)];
  rest := [[Integers() ! x : x in Decomposition(CTH, Restriction(psi, H))] : psi in CT];
  sols := solve(rest, target, 1, [0 : j in [1..#target]]);
  for s in sols do
    psi := &+[s[i] * CT[i] : i in [1..#CT]];
    ok := true; F := [];
    for c in clG do
      if c[1] eq 1 then Append(~F, 0); continue; end if;
      v := 2 - psi(c[3]) - ComplexConjugate(psi(c[3]));
      if not IsCoercible(Integers(), v) then ok := false; break; end if;
      v := Integers() ! v;
      if v lt 0 then ok := false; break; end if;
      Append(~F, v);
    end for;
    if not ok then continue; end if;
    sumF := &+[F[i] * clG[i][2] : i in [1..#clG]];
    num := 32 - sumF + 2 * #G;
    if num mod (2 * #G) ne 0 then continue; end if;
    h := num div (2 * #G);
    if h ne Integers() ! InnerProduct(psi, CT[1]) then continue; end if;
    E := [0 : c in cyc];
    good := true;
    for i in [1..#cyc] do
      e := F[cidx[i]] - &+[Integers() | ncon[i][j] * E[j] : j in [1..i-1]];
      if e lt 0 or e mod idx[i] ne 0 then good := false; break; end if;
      E[i] := e;
    end for;
    if not good then continue; end if;
    sig := [<cyc[i]`order, E[i] div idx[i]> : i in [1..#cyc] | E[i] gt 0];
    Append(~out, <h, sig>);
  end for;
  return out;
end function;
for n in ords do
  nG := NumberOfSmallGroups(n);
  log(Sprintf("ORDER %o: %o groups", n, nG));
  nsurv := 0; ncand := 0;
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
    D := prep(G);
    for H in Hs do
      ok, phi0 := IsIsomorphic(M, H);
      AH := AutomorphismGroup(H);
      clH := Classes(H);
      cmH := ClassMap(H);
      // permutation action of Aut(H) on the classes of H
      cperm := func< a | Sym(#clH) ! [cmH(a(c[3])) : c in clH] >;
      CP := sub< Sym(#clH) | [cperm(AH.i) : i in [1..Ngens(AH)]] >;
      vec0 := [0 : c in clH];
      for x in M do vec0[cmH(phi0(x))] := trM(x); end for;
      seen := {};
      for pi in CP do
        // vec(c) = chi(phi^-1(c)) with phi = phi0 * a: class c = a(phi0(x)) -> trM(x)
        vec := [vec0[i] : i in [1..#clH]];
        for i in [1..#clH] do vec[i^pi] := vec0[i]; end for;
        if vec in seen then continue; end if;
        Include(~seen, vec);
        a := 0; phi := phi0;
        chiH := CharacterRing(H) ! vec;
        res := test(G, D, H, chiH);
        if #res gt 0 then
          nsurv +:= 1;
          // genus-7 involutions of H under this embedding (transported trace -3) and their centralizers
          y7 := [y : y in H | Order(y) eq 2 and vec[cmH(y)] eq -3];
          cs := {* #Centralizer(G, y) : y in y7 *};
          zz := [y : y in Center(H) | Order(y) eq 2 and vec[cmH(y)] eq 1 and y in DerivedSubgroup(H)];
          nv := {* #Normalizer(G, sub< H | y, zz[1] >) : y in y7 *};
          nm := #Normalizer(G, H);
          str := Sprintf("SURVIVOR n %o id %o %o |C(s2)| %o |N(V)| %o |N(M)| %o  results %o", n, id, GroupName(G), cs, nv, nm, res);
          print str; log(str);
        end if;
      end for;
    end for;
  end for;
  str := Sprintf("DONE ORDER %o: %o groups with a subgroup ~ M, %o surviving embeddings", n, ncand, nsurv);
  print str; log(str);
end for;
quit;
