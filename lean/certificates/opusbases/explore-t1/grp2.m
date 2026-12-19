// Group structure of Aut via the function field (AutomorphismGroup(FldFun) returns a group + map).
// usage: magma -b key:=r27 grp2.m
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
K := AlgorithmicFunctionField(FunctionField(C));
res := [* AutomorphismGroup(K) *];
G := res[1];
printf "KEY %o p %o type %o order %o\n", key, p, Type(G), #G;
if Type(G) eq GrpFP then G := CosetImage(G, sub<G | >); end if;
printf "GroupName %o\n", GroupName(G);
A := AutomorphismGroup(G);
for o in [2, 3, 4, 9, 27] do
  Ns := [N`subgroup : N in NormalSubgroups(G) | N`order eq o];
  printf "normal subgroups of order %o: %o\n", o, #Ns;
  for N in Ns do
    printf "  %o characteristic %o\n", GroupName(N), &and[ sub<G | [b(x) : x in Generators(N)]> eq N : b in Generators(A)];
  end for;
end for;
printf "Sylow 3: %o, Sylow 2: %o, centre %o, derived %o\n", GroupName(SylowSubgroup(G, 3)), GroupName(SylowSubgroup(G, 2)), GroupName(Centre(G)), GroupName(DerivedSubgroup(G));
quit;
