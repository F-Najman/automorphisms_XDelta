SetColumns(0);
SetMemoryLimit(40*10^9);
P<x1,x2,x3,x4,x5,x6> := ProjectiveSpace(Rationals(), 5);
R := CoordinateRing(P);
QS := [ -x2^2 + x1*x3 - x5^2 - x5*x6,
 -x2*x3 + x1*x4 - x5^2 - x5*x6,
 -x3^2 - x4^2 + x1*x5 + x4*x5 - x5^2 - x6^2,
 -x3*x4 + x5^2 + x1*x6 + x4*x6 - x6^2,
 -x3^2 + x2*x4 - x5*x6,
 -x3*x4 + x2*x5 - x4*x5 + x5^2 - x6^2,
 -x4^2 + x5^2 + x2*x6 - x4*x6 + 2*x5*x6 - 2*x6^2,
 -x4^2 + x3*x5 - x4*x6 + x5*x6 - x6^2,
 -x4*x5 + x5^2 + x3*x6 - x4*x6 + x5*x6 - x6^2];
q := x1^2 + 2*x1*x2 + 3*x2^2 - x3^2 - 5*x4^2 - 10*x4*x5 + 14*x5^2 - 16*x4*x6 + 24*x5*x6 - 7*x6^2;
Bsch := Scheme(P, QS cat [q]);
PD := PrimaryDecomposition(Ideal(Bsch));
for J in PD do
  G := GroebnerBasis(J);
  lin := [g : g in G | TotalDegree(g) eq 1];
  print "component: linear forms in ideal:", #lin;
  for l in lin do print "   ", l; end for;
  Z := Scheme(P, J);
  pts, K := PointsOverSplittingField(Z);
  print "  field", K, "degree", Degree(K);
end for;
quit;
