// Exclude a degree-seven quotient with branch partitions 2^2 1^3, 3^2 1, 7.
// The affine coordinate puts the two triple roots at 0 and 1 and the pole at infinity.
for k in [0,127] do
    F := k eq 0 select Rationals() else GF(k);
    A<c> := PolynomialRing(F);
    T<x> := PolynomialRing(FieldOfFractions(A));
    p := x^3*(x-1)^3*(x-c);
    q := 7*x^2-(6*c+4)*x+3*c;
    assert Derivative(p) eq x^2*(x-1)^2*q;
    b,r := Quotrem(p,q^2);
    u := (4*c^2-11*c+8)*(4*c^2+3*c+1);
    // p-v has a double zero at each of the two remaining critical points.
    // Thus q^2 divides p-v. Its division remainder must be constant.
    assert 2401*Coefficient(r,3) eq 27*u;
    // The four marked source points are the three simple roots of b and c.
    quart := 16807*(x-c)*b;
    a1,a2,a3,a4,a5 := Explode(Reverse(Coefficients(quart)));
    I := 12*a1*a5-3*a2*a4+a3^2;
    J := 72*a1*a3*a5+9*a2*a3*a4-27*a1*a4^2-27*a2^2*a5-2*a3^3;
    actual := F!(-2725888)/64827;
    if k eq 127 then assert actual eq 72; end if;
    obstruction := A!(actual*(4*I^3-J^2)-6912*I^3);
    assert GCD(u,obstruction) eq 1;
end for;
print "The four branch points exclude the septic passport over C and in characteristic 127.";
