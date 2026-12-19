// Row 27: for every generating vector (a, b, c, d) of G108 = C3.S3^2 with orders (2, 2, 2, 3) and
// abcd = 1 (the modular signature (0; 2,2,2,3)), the genus of C/N for the normal subgroups N of
// orders 3 and 9 (Riemann-Hurwitz on the coset action), and the image of these quotients' groups.
// usage: magma -b quot27.m
SetColumns(0);
SetMemoryLimit(16*10^9);
H := SmallGroup(432, 734);
G := [S`subgroup : S in Subgroups(H : OrderEqual := 108) | GroupName(S`subgroup) eq "C3.S3^2"][1];
Ns := [N`subgroup : N in NormalSubgroups(G) | N`order in {3, 9}];
function qgenus(G, N, vec)
  phi, Q := CosetAction(G, N);
  d := Index(G, N);
  rh := -2 * d;
  for c in vec do rh +:= d - #Orbits(sub<Q | phi(c)>); end for;
  return (rh + 2) div 2;
end function;
invs := [x : x in G | Order(x) eq 2];
res := {};
for a in invs do for b in invs do for c in invs do
  d := (a * b * c)^-1;
  if Order(d) ne 3 then continue; end if;
  if sub<G | a, b, c> ne G then continue; end if;
  // genus of C itself must be 10
  if qgenus(G, sub<G | >, [a, b, c, d]) ne 10 then continue; end if;
  Include(~res, [<#N, GroupName(N), qgenus(G, N, [a, b, c, d])> : N in Ns]);
end for; end for; end for;
printf "quotient genera (order, name, genus) over all generating vectors: %o\n", res;
quit;
