Read("search.g");
# groups of order 64 with a (4,4,4) generating vector (O = core of a Sylow 2-subgroup at order 384)
for i in [1..NumberSmallGroups(64)] do
  O := SmallGroup(64, i);
  if 16 mod Product(AbelianInvariants(O)) <> 0 then continue; fi;
  vs := ExtVectors(O, [4,4,4]);
  if vs = [] then continue; fi;
  F := FrattiniSubgroup(O);
  A := AutomorphismGroup(O);
  Print("id ", i, " ", StructureDescription(O), " vectors ", Length(vs), " |Phi| ", Size(F),
    " |Aut| ", Size(A), " 3 | |Aut|: ", Size(A) mod 3 = 0, " abinv ", AbelianInvariants(O), "\n");
od;
QUIT;
