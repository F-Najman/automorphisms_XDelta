// Row 27: for every group H of order 216, 324, 432 (SmallGroups) and every subgroup S of H
// isomorphic to the modular group G108 = Aut(X_Delta(54) mod 433), test whether the unique normal
// subgroup D of order 3 of S (the deck group) is normal in H; for the H where it is not, test the
// triangle signatures left by NearHurwitzWork (216: (2,3,12),(2,4,6),(3,3,4); 324: (2,3,9);
// 432: (2,3,8)).
// usage: magma -b overgroups.m
SetColumns(0);
SetMemoryLimit(24*10^9);
key := "r27";
g, Nlev, modcount, Quads := eval (Read("model_" cat key cat ".m") cat " return g, Nlev, modcount, Quads;");
p := 433; F := GF(p);
P := ProjectiveSpace(F, g - 1); R := CoordinateRing(P);
C := Curve(P, [R ! q : q in Quads]);
G := AutomorphismGroup(AlgorithmicFunctionField(FunctionField(C)));
G := CosetImage(G, sub<G | >);
printf "G108 = %o\n", GroupName(G);
sigs := AssociativeArray();
sigs[216] := [[2,3,12],[2,4,6],[3,3,4]]; sigs[324] := [[2,3,9]]; sigs[432] := [[2,3,8]];
function HasSig(H, s)
  // generating pair x, y with orders s[1], s[2] and xy of order s[3]
  cls := ConjugacyClasses(H);
  for c1 in cls do if c1[1] ne s[1] then continue; end if;
    x := c1[3];
    for y in H do
      if Order(y) eq s[2] and Order(x * y) eq s[3] and sub<H | x, y> eq H then return true; end if;
    end for;
  end for;
  return false;
end function;
for n in [216, 324, 432] do
  bad := 0;
  for i in [1..NumberOfSmallGroups(n)] do
    H := SmallGroup(n, i);
    Ss := [S`subgroup : S in Subgroups(H : OrderEqual := 108)];
    for S in Ss do
      if not IsIsomorphic(S, G) then continue; end if;
      D := [N`subgroup : N in NormalSubgroups(S) | N`order eq 3][1];
      if not IsNormal(H, D) then
        sg := [s : s in sigs[n] | HasSig(H, s)];
        printf "order %o, SmallGroup %o (%o): deck NOT normal; signatures %o\n", n, i, GroupName(H), sg;
        if #sg gt 0 then bad +:= 1; end if;
        break;
      end if;
    end for;
  end for;
  printf "ORDER %o: groups with non-normal deck and an admissible signature: %o\n", n, bad;
end for;
quit;
