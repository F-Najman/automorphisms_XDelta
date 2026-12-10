// Run in this directory with magma -b verify_sextic_tower.m.
load "geometric_upper.m";
assert upperCharacteristic eq 0;

// The order eliminates the cubic and quadratic coordinates before a.
Z<w,b,a> := PolynomialRing(K,3,"lex");
L := 2*a^3-9*a^2+14*a-8;
s := a^2-a+1;
t := -2*a^2+5*a-4;
c1 := 2*a^5-9*a^4+12*a^3+13*a^2-48*a+30;
c0 := -4*a^5+24*a^4-57*a^3+49*a^2+21*a-42;
relations := GroebnerBasis(Ideal([b^2-s*b-t,w^3-L^2*(c1*b+c0)]));
H := 3*L^2;
scaled := [3*L*(a*b-b+2)*w,H*b^2,(t+2*b)*w^2,3*L*(b+1)*w,
    H*(a*(b-2)+3),3*L*a*w,H*b,3*L*w,H];
original := [NormalForm(16*Evaluate(s,scaled),relations): s in invariantSections];

for A in matrices do
    transformed := [&+[scaled[i]*A[i,j] : i in [1..9]] : j in [1..9]];
    sections := [NormalForm(16*Evaluate(s,transformed),relations): s in invariantSections];
    lm := LeadingMonomial(original[1]);
    mu := MonomialCoefficient(sections[1],lm)/LeadingCoefficient(original[1]);
    assert mu ne 0;
    assert &and[sections[i] eq mu*original[i] : i in [1..2]];
    print Eltseq(mu);
end for;
print "All four sextic substitutions verified on the denominator-cleared chart.";
