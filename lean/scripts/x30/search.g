# Which groups G of order n with a genus-zero signature sig act on a genus-9 surface
# extending the action of M on X1(30)?  Necessary condition tested: some subgroup H of G
# is isomorphic to M, and under some isomorphism M -> H the fixed-point numbers of
# corresponding elements agree (the class function computed from the branch data).
Read("mgroup.data");
M := Group(gens.dia7, gens.dia11, gens.dia13, gens.W2, gens.W3, gens.W5);
clsM := ConjugacyClasses(M);
ellCls := [10, 5, 2, 2, 11];   # classes of the five branch generators (w5, w6, w15, w15, w30)
fixInM := function(m)
  local s, i, j, c;
  if m = One(M) then return 0; fi;
  s := 0;
  for i in ellCls do
    c := clsM[i];
    if m in c then s := s + Size(Centralizer(M, m)) / 2; fi;
  od;
  return s;
end;
eltsM := AsList(M);
fixM := List(eltsM, fixInM);
Assert(0, Sum(fixM) = 80);
autM := AutomorphismGroup(M);
autList := AsList(autM);
idM := IdGroup(M);

ExtFix := function(G, vec, sig)
  # class function: fix(h) = sum_i |C_G(h)|/m_i * #{1 <= k < m_i : x_i^k ~ h}
  local cls, f, i, k, pos;
  cls := ConjugacyClasses(G);
  f := List(cls, c -> 0);
  for i in [1..Length(vec)] do
    for k in [1..sig[i]-1] do
      pos := PositionProperty(cls, c -> vec[i]^k in c);
      f[pos] := f[pos] + Size(Centralizer(G, vec[i]^k)) / sig[i];
    od;
  od;
  return [cls, f];
end;

ExtCompatible := function(G, cf, Hs)
  local cls, f, H, phi, fixH, a, ok, m, i;
  cls := cf[1]; f := cf[2];
  for H in Hs do
    phi := IsomorphismGroups(M, H);
    fixH := function(h) if h = One(G) then return 0; fi;
      return f[PositionProperty(cls, c -> h in c)]; end;
    # fixed numbers of images of the elements of M
    for a in autList do
      ok := true;
      for i in [1..Length(eltsM)] do
        if fixH(Image(phi, Image(a, eltsM[i]))) <> fixM[i] then ok := false; break; fi;
      od;
      if ok then return [H, a]; fi;
    od;
  od;
  return fail;
end;

ExtVectors := function(G, sig)
  # generating vectors up to conjugation of the first entry; deduplicated by class data
  local cls, reps, elts, byOrder, out, seen, x1, rest, key, r, v, last, tuples, t, prod;
  cls := ConjugacyClasses(G);
  elts := AsList(G);
  byOrder := e -> Filtered(elts, g -> Order(g) = e);
  reps := List(Filtered(cls, c -> Order(Representative(c)) = sig[1]), Representative);
  out := []; seen := [];
  for x1 in reps do
    if Length(sig) = 3 then
      tuples := List(byOrder(sig[2]), y -> [y]);
    else
      tuples := Cartesian(byOrder(sig[2]), byOrder(sig[3]));
    fi;
    for t in tuples do
      prod := x1 * Product(t);
      last := prod^-1;
      if Order(last) <> sig[Length(sig)] then continue; fi;
      v := Concatenation([x1], t, [last]);
      key := List([1..Length(v)], i -> List([1..sig[i]-1], k -> PositionProperty(cls, c -> v[i]^k in c)));
      if key in seen then continue; fi;
      if Size(Subgroup(G, v)) <> Size(G) then continue; fi;
      Add(seen, key); Add(out, v);
    od;
  od;
  return out;
end;

ExtSearch := function(n, sig, filterAb)
  local nr, i, G, Hs, vs, v, cf, c, hits, cand;
  hits := [];
  nr := NumberSmallGroups(n);
  for i in [1..nr] do
    G := SmallGroup(n, i);
    if not filterAb(AbelianInvariants(G)) then continue; fi;
    Hs := Filtered(List(ConjugacyClassesSubgroups(SylowSubgroup(G, 2)), Representative),
      H -> Size(H) = 32 and IdGroup(H) = idM);
    if Hs = [] then continue; fi;
    # subgroups of G up to G-conjugacy are enough, but Sylow classes may repeat: harmless
    vs := ExtVectors(G, sig);
    for v in vs do
      cf := ExtFix(G, v, sig);
      c := ExtCompatible(G, cf, Hs);
      if c <> fail then
        Add(hits, [n, i, sig, v]);
        Print("HIT order ", n, " id ", i, " ", StructureDescription(G), " sig ", sig, "\n");
        break;
      fi;
    od;
  od;
  Print("DONE order ", n, " sig ", sig, " hits ", List(hits, h -> h[2]), "\n");
  return hits;
end;
