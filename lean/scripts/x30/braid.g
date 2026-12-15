# Hurwitz (braid + Aut(M)) orbits of generating vectors of M of signature (2,2,2,2,2)
# whose classes are those of X1(30) -> X1(30)/M.
Read("mgroup.data");
M := Group(gens.dia7, gens.dia11, gens.dia13, gens.W2, gens.W3, gens.W5);
clsM := ConjugacyClasses(M);
target := SortedList([10, 5, 2, 2, 11]);
inv := Filtered(AsList(M), g -> Order(g) = 2);
clsOf := g -> PositionProperty(clsM, c -> g in c);
inv := Filtered(inv, g -> clsOf(g) in target);
vecs := [];
for a in inv do for b in inv do for c in inv do for d in inv do
  e := (a*b*c*d)^-1;
  if Order(e) <> 2 then continue; fi;
  v := [a,b,c,d,e];
  if SortedList(List(v, clsOf)) <> target then continue; fi;
  if Size(Group(v)) <> 32 then continue; fi;
  Add(vecs, v);
od; od; od; od;
Print("vectors ", Length(vecs), "\n");
A := AsList(AutomorphismGroup(M));
braid := function(v, i)
  local w; w := ShallowCopy(v);
  w[i] := v[i] * v[i+1] * v[i]^-1; w[i+1] := v[i]; return w; end;
key := v -> Position(vecs, v);
seen := BlistList([1..Length(vecs)], []);
orbits := [];
for s in [1..Length(vecs)] do
  if seen[s] then continue; fi;
  orb := [s]; seen[s] := true; q := [s];
  while q <> [] do
    k := Remove(q); v := vecs[k];
    nbrs := Concatenation(List([1..4], i -> braid(v, i)),
      List([1..4], i -> braid(braid(braid(v, i), i), i)),   # inverse braid (order-2 entries)
      List(A, a -> List(v, x -> Image(a, x))));
    for w in nbrs do
      j := key(w);
      if j <> fail and not seen[j] then seen[j] := true; Add(orb, j); Add(q, j); fi;
    od;
  od;
  Add(orbits, orb);
od;
Print("orbits ", List(orbits, Length), "\n");
QUIT;
