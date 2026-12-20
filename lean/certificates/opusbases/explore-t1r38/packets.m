// Hecke packets of S_2(Gamma_0(120)) and the action of the modular group M on them.
// usage: magma -b packets.m > packets.log
SetColumns(0);
SetMemoryLimit(40*10^9);
N := 120;
S := CuspForms(Gamma0(N), 2);
g := Dimension(S);
prec := 200;
B := [qExpansion(f, prec) : f in Basis(S)];
Mq := Matrix(Rationals(), [[Coefficient(f, n) : n in [1..prec-1]] : f in B]);
W3 := ChangeRing(AtkinLehnerOperator(S, 3), Rationals());
W5 := ChangeRing(AtkinLehnerOperator(S, 5), Rationals());
W8 := ChangeRing(AtkinLehnerOperator(S, 8), Rationals());
imgs := Matrix(Rationals(), [[(-1)^n * Coefficient(f, n) : n in [1..prec-1]] : f in B]);
T2 := Solution(Mq, imgs);
Z := (W8*T2)^2;
// Hecke operators at good primes, computed from q-expansions (row convention as for T2)
Tp := function(p)
  im := Matrix(Rationals(), [[Coefficient(f, p*n) + (n mod p eq 0 select p*Coefficient(f, n div p) else 0) : n in [1..(prec-1) div p]] : f in B]);
  return Solution(Submatrix(Mq, 1, 1, g, (prec-1) div p), im);
end function;
T7 := ChangeRing(HeckeOperator(S, 7), Rationals()); T11 := ChangeRing(HeckeOperator(S, 11), Rationals()); T13 := ChangeRing(HeckeOperator(S, 13), Rationals());
assert T7*T11 eq T11*T7;
for X in [W3, W5, W8, T2] do assert X*T7 eq T7*X and X*T11 eq T11*X; end for;
print "M commutes with T7, T11";
// packets: joint eigenspaces (generalized) of T7, T11, T13
P<x> := PolynomialRing(Rationals());
f7 := CharacteristicPolynomial(T7);
printf "charpoly T7 = %o\n", Factorization(f7);
printf "charpoly T11 = %o\n", Factorization(CharacteristicPolynomial(T11));
printf "charpoly T13 = %o\n", Factorization(CharacteristicPolynomial(T13));
// decompose by T7 + 3 T11 + 7 T13 (generic combination)
A := T7 + 3*T11 + 7*T13;
fa := Factorization(CharacteristicPolynomial(A));
packs := [];
for fe in fa do
  K := Kernel(Evaluate(fe[1], A)^fe[2]);

  Bk := BasisMatrix(K);
  // eigenvalues of T7, T11, T13 on K (as char polys)
  restr := func< X | Solution(Bk, Bk*X) >;
  printf "PACKET dim %o: T7 %o T11 %o T13 %o\n", Dimension(K), Factorization(CharacteristicPolynomial(restr(T7))),
    Factorization(CharacteristicPolynomial(restr(T11))), Factorization(CharacteristicPolynomial(restr(T13)));
  for nm in [<"w3", W3>, <"w5", W5>, <"w15", W3*W5>, <"z", Z>, <"w3z", W3*Z>, <"w5z", W5*Z>, <"w15z", W3*W5*Z>,
             <"s2", T2>, <"w3w8", W3*W8>, <"w3w5w8", W3*W5*W8>, <"w3w5s2", W3*W5*T2>, <"w8", W8>] do
    R := restr(nm[2]);
    printf "   %-7o trace %o  (+1-dim %o)\n", nm[1], Trace(R), (Dimension(K) + Integers()!Trace(R)) div 2;
  end for;
  // dims of invariants of genus-3 subgroups <t, z>
  for nm in [<"<s2,z>", T2>, <"<w3w8,z>", W3*W8>, <"<w3w5w8,z>", W3*W5*W8>, <"<w3w5s2,z>", W3*W5*T2>] do
    R1 := restr(nm[2]); R2 := restr(Z);
    I1 := IdentityMatrix(Rationals(), Nrows(R1)); inv := Dimension(Kernel(R1 - I1) meet Kernel(R2 - I1));
    printf "   inv %-12o %o\n", nm[1], inv;
  end for;
end for;
// newforms for reference
for d in Divisors(N) do
  if d lt 11 then continue; end if;
  Sn := NewSubspace(CuspForms(Gamma0(d), 2));
  if Dimension(Sn) eq 0 then continue; end if;
  for nf in Newforms(Sn) do
    f := nf[1];
    printf "newform level %o: a_p (p=7,11,13,17,19,23) = %o\n", d, [Coefficient(f, p) : p in [7,11,13,17,19,23]];
  end for;
end for;
quit;
