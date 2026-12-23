// Row 27, last candidate: Aut = AGL(2,3) (order 432) with signature (0; 2,3,8). For every generating
// triple (x, y, xy) of orders (2, 3, 8) and every subgroup S = G108 (modular group, C3.S3^2), compute
// the signature of the restricted action C -> C/S, to compare with the modular signature (0; 2,2,2,3).
// usage: magma -b agl23.m
SetColumns(0);
SetMemoryLimit(16*10^9);
H := SmallGroup(432, 734);
printf "H = %o\n", GroupName(H);
G108 := [S`subgroup : S in Subgroups(H : OrderEqual := 108) | GroupName(S`subgroup) eq "C3.S3^2"];
printf "subgroups C3.S3^2 (up to conjugacy): %o\n", #G108;
function sig(S, gens)
  // gens: cone generators c_i (product = 1) of the triangle action of H; returns genus and cone orders of C/S
  phi, Q := CosetAction(H, S);
  d := Index(H, S);
  cones := [];
  rh := -2 * d;   // 2g(S) - 2 = d*(2*0 - 2) + sum over cones of (d - #orbits)
  for c in gens do
    m := Order(c);
    orbs := Orbits(sub<Q | phi(c)>);
    for o in orbs do
      l := #o;
      if m div l gt 1 then Append(~cones, m div l); end if;
    end for;
    rh +:= d - #orbs;
  end for;
  return (rh + 2) div 2, Sort(cones);
end function;
res := {};
for x in H do
  if Order(x) ne 2 then continue; end if;
  for y in H do
    if Order(y) ne 3 or Order(x * y) ne 8 then continue; end if;
    if sub<H | x, y> ne H then continue; end if;
    for S in G108 do
      gS, cS := sig(S, [x, y, (x * y)^-1]);
      Include(~res, <gS, cS>);
    end for;
  end for;
end for;
printf "restricted signatures of G108 (genus, cone orders): %o\n", res;
quit;
