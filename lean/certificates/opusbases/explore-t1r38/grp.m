// Modular automorphism group M of X_0(120) acting on S_2(Gamma_0(120)) (canonical representation).
// usage: magma -b grp.m > grp.log
SetColumns(0);
SetMemoryLimit(40*10^9);
N := 120;
S := CuspForms(Gamma0(N), 2);
g := Dimension(S);
prec := 200;
B := [qExpansion(f, prec) : f in Basis(S)];
Mq := Matrix(Rationals(), [[Coefficient(f, n) : n in [1..prec-1]] : f in B]);
W := AssociativeArray();
for d in [3, 5, 8] do
  W[d] := ChangeRing(AtkinLehnerOperator(S, d), Rationals());
  printf "W_%o^2 eq 1: %o\n", d, W[d]^2 eq 1;
end for;
imgs := Matrix(Rationals(), [[(-1)^n * Coefficient(f, n) : n in [1..prec-1]] : f in B]);
T2 := Solution(Mq, imgs);
assert T2 * Mq eq imgs;
printf "T2^2 eq 1: %o\n", T2^2 eq 1;
// sanity: W_d via Basis(S) is a row-action matrix?  test: W applied to q-exps gives cusp forms
G := MatrixGroup<g, Rationals() | W[3], W[5], W[8], T2>;
printf "order M = %o\n", #G;
id := IdentifyGroup(G);
printf "IdentifyGroup %o\n", id;
A, phi := SmallGroup(id[1], id[2]), 0;
printf "GroupName %o\n", GroupName(SmallGroup(id[1], id[2]));
Z := Center(G);
printf "#Center %o\n", #Z;
names := ["w3", "w5", "w8", "s2"];
gensG := [G.i : i in [1..Ngens(G)]];
// enumerate elements with words
F := FreeGroup(4);
els := [* *];
seen := {@ G!1 @};
words := [Id(F)];
frontier := [1];
while #frontier gt 0 do
  nf := [];
  for i in frontier do
    for j in [1..4] do
      x := seen[i] * gensG[j];
      if not x in seen then
        Include(~seen, x);
        Append(~words, words[i] * F.j);
        Append(~nf, #seen);
      end if;
    end for;
  end for;
  frontier := nf;
end while;
printf "enumerated %o\n", #seen;
wordstr := function(w)
  s := "";
  for l in Eltseq(w) do
    s cat:= (s eq "" select "" else "*") cat names[Abs(l)];
  end for;
  return s eq "" select "1" else s;
end function;
s2 := G!T2;
for i in [1..#seen] do
  x := seen[i];
  o := Order(x);
  tr := Trace(Matrix(x));
  line := Sprintf("%-16o ord %o tr %o comm_s2 %o central %o", wordstr(words[i]), o, tr, x*s2 eq s2*x, x in Z);
  if o eq 2 then
    h := (g + Integers()!tr) div 2;
    r := 2*g + 2 - 4*h;
    line cat:= Sprintf("  quot_genus %o fixed %o", h, r);
  end if;
  print line;
end for;
// regular permutation representation via the enumerated elements
elts := [x : x in seen];
perm := func< y | Sym(#elts) ! [Index(seen, e * y) : e in elts] >;
P := sub< Sym(#elts) | [perm(x) : x in gensG] >;
iso := hom< G -> P | [perm(x) : x in gensG] >;
printf "perm order %o\n", #P;
tr := func< p | Trace(Matrix(seen[1^p])) >;  // 1 = identity index; 1^p = index of identity*y
genusP := func< H | Integers()!((&+[tr(h) : h in H]) / #H) >;
print "Classes:";
for c in ConjugacyClasses(P) do
  printf "  ord %o size %o tr %o word %o\n", c[1], c[2], tr(c[3]), wordstr(words[1^c[3]]);
end for;
print "Subgroups (up to conjugacy): order, #conj, normal?, quotient genus, name, gens";
for s in Subgroups(P) do
  H := s`subgroup;
  printf "  ord %o len %o normal %o genus %o %o gens %o\n", s`order, s`length, IsNormal(P, H), genusP(H), GroupName(H), [wordstr(words[1^h]) : h in Generators(H)];
end for;
print "Characteristic subgroups:";
AP := AutomorphismGroup(P);
for s in Subgroups(P) do
  H := s`subgroup;
  if s`length eq 1 and forall{a : a in Generators(AP) | a(H) eq H} then
    printf "  char ord %o genus %o %o gens %o\n", s`order, genusP(H), GroupName(H), [wordstr(words[1^h]) : h in Generators(H)];
  end if;
end for;
quit;
