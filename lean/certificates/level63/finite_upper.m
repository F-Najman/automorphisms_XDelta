// Run in this directory with magma -b finite_upper.m.
load "verify.m";
ell := 127;
F := GF(ell^2);
RF := PolynomialRing(F,9);
special := Curve(ProjectiveSpace(RF),[RF!q : q in quadrics]);
assert Dimension(special) eq 1 and Degree(special) eq 16;
G127 := AutomorphismGroup(special);
assert #G127 eq 96;
print "The automorphism group over F_(127^2) has order 96.";

// Verify the polynomial used by the Lean root-of-unity-ratio certificate.
T127 := HeckeOperator(CuspidalSubspace(ModularSymbols(chars,2,1)),ell);
u := CharacteristicPolynomial(T127);
assert u eq (t-8)^2*t^3*(t+16)^4;
assert &and[Evaluate(c,ell) eq 1 : c in chars];
print "Hecke polynomial at 127 checked; Frobenius factors have constant term 127.";
