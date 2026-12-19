// Structure of Aut(C mod p) as a permutation group on the orbit of the cusp (1:0:...:0) plus a few
// more points; normal subgroups of small order and whether they are characteristic.
// usage: magma -b key:=r27 grp.m
SetColumns(0);
SetMemoryLimit(24*10^9);
g, Nlev, modcount, Quads := eval (Read("model_" cat key cat ".m") cat " return g, Nlev, modcount, Quads;");
L := LCM(Nlev, 24);
p := L + 1;
while not IsPrime(p) do p +:= L; end while;
F := GF(p);
P := ProjectiveSpace(F, g - 1);
R := CoordinateRing(P);
C := Curve(P, [R ! q : q in Quads]);
auts := Automorphisms(C);
printf "KEY %o p %o #auts %o\n", key, p, #auts;
P0 := C ! ([1] cat [0 : i in [2..g]]);
pts := [P0];
SetSeed(5);
while #pts lt 3 do
  h := &+[Random(F) * R.i : i in [1..g]];
  for pt in Points(Scheme(P, [R ! q : q in Quads] cat [h])) do Append(~pts, C ! Eltseq(pt)); end for;
end while;
orb := {@ @};
for Q0 in pts do for m in auts do Include(~orb, m(Q0)); end for; end for;
printf "points in union of orbits: %o\n", #orb;
perms := [[Index(orb, m(x)) : x in orb] : m in auts];
G := PermutationGroup<#orb | perms>;
printf "order %o, GroupName %o\n", #G, GroupName(G);
A := AutomorphismGroup(G);
for o in [2, 3, 4, 9] do
  Ns := [N`subgroup : N in NormalSubgroups(G) | N`order eq o];
  printf "normal subgroups of order %o: %o\n", o, #Ns;
  for N in Ns do
    printf "  %o characteristic %o\n", GroupName(N), &and[ sub<G | [b(x) : x in Generators(N)]> eq N : b in Generators(A)];
  end for;
end for;
printf "Sylow 3: %o, Sylow 2: %o, centre %o\n", GroupName(SylowSubgroup(G, 3)), GroupName(SylowSubgroup(G, 2)), GroupName(Centre(G));
quit;
