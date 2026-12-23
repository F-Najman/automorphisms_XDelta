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
E := Curve(P, QS);
print "E genus", Genus(E), "degree", Degree(E);
Bsch := Scheme(P, QS cat [q]);
print "dim B", Dimension(Bsch), "degree", Degree(Bsch);
I := Ideal(Bsch);
PD := PrimaryDecomposition(I);
print "components", #PD;
for J in PD do
  Z := Scheme(P, J);
  print "  degree", Degree(Z);
end for;
// Weierstrass model and j
Ew, phi := EllipticCurve(E, E![1,0,0,0,0,0]) ;
print "E", Ew, "j", jInvariant(Ew), "cond", Conductor(MinimalModel(Ew));
quit;
