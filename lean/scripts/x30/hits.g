# For each group G found by search.g, and each compatible embedding of M, report:
# |N_G(K)|, |N_G(K)/K| (base automorphisms lifting to X1(30)), |C_G(j)| (descent: = |G|),
# the order of the image of descent |C_G(j)|/2, and whether K, M are normal.
Read("search.g");
Report := function(n, i, sig)
  local G, vs, Hs, v, cf, c, H, K, j, NK, Cj, seen, key;
  G := SmallGroup(n, i);
  Hs := Filtered(List(ConjugacyClassesSubgroups(SylowSubgroup(G, 2)), Representative),
      H -> Size(H) = 32 and IdGroup(H) = idM);
  vs := ExtVectors(G, sig);
  seen := [];
  for v in vs do
    cf := ExtFix(G, v, sig);
    for H in Hs do
      c := ExtCompatible(G, cf, [H]);
      if c = fail then continue; fi;
      K := Subgroup(H, List(AsList(H), h -> h^2));
      j := First(AsList(K), x -> Order(x) = 2);
      NK := Normalizer(G, K); Cj := Centralizer(G, j);
      key := [Size(NK), Size(Cj), IsNormal(G, K), IsNormal(G, H)];
      if not key in seen then
        Add(seen, key);
        Print("order ", n, " id ", i, " sig ", sig, ": |K|=", Size(K), " |N(K)|=", Size(NK),
          " |N(K)/K|=", Size(NK)/Size(K), " |C(j)|=", Size(Cj), " K normal ", IsNormal(G, K),
          " M normal ", IsNormal(G, H), "\n");
      fi;
    od;
  od;
end;
Report(64, 134, [2,2,2,4]); Report(64, 135, [2,2,2,4]);
Report(96, 193, [2,2,2,3]);
Report(128, 134, [2,4,8]); Report(128, 136, [2,4,8]);
Report(192, 990, [2,4,6]);
Report(320, 1582, [2,4,5]);
QUIT;
