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
l1 := x1 + 3*x2 + 5*x3 + x4 - 8*x5 - 13*x6;
l2 := x1 - x2 + x3 + x4 - x6;
// q = c l1 l2 mod I2(E)?
V := VectorSpace(Rationals(), 21);
mons := MonomialsOfDegree(R, 2);
vec := func<f | V![MonomialCoefficient(f, m) : m in mons]>;
W := sub<V | [vec(Q) : Q in QS]>;
for c in [-10..10] do
  if c ne 0 and vec(q - c*l1*l2) in W then print "q = c l1 l2 mod I2(E), c =", c; end if;
end for;
// splitting field of all 12 points
Bsch := Scheme(P, QS cat [q]);
pts, K := PointsOverSplittingField(Bsch);
print "K", K, AbsoluteDegree(K);
pts := [p : p in pts];
print #pts;
// matroid of 6-subsets
idx := [1..#pts];
dep := [];
for S in Subsets(Set(idx), 6) do
  M := Matrix([[pts[i][j] : j in [1..6]] : i in Sort(SetToSequence(S))]);
  if Determinant(M) eq 0 then Append(~dep, Sort(SetToSequence(S))); end if;
end for;
print "dependent 6-sets", #dep;
for S in dep do print S, [l1 eq 0 select 0 else Evaluate(l1, Eltseq(pts[i])) eq 0 select 1 else 2 : i in S]; end for;
// 5-subsets dependent?
d5 := 0;
for S in Subsets(Set(idx), 5) do
  M := Matrix([[pts[i][j] : j in [1..6]] : i in Sort(SetToSequence(S))]);
  if Rank(M) lt 5 then d5 +:= 1; end if;
end for;
print "dependent 5-sets", d5;
quit;
