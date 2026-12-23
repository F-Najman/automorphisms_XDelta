// Independent cross-check for Table 1 row 32 with Magma's modular symbols (not a Lean premise).
// Run from lean/: magma -b certificates/opusbases/t1r32/check.m
// Expected: chi(2) = 1: dim 7, T_11 charpoly (x-4)^3 (x^2+6x+4)^2;
//           chi(2) = -1: dim 6, T_11 charpoly x^6, and T_11 = 0.
SetColumns(0);
SetMemoryLimit(40*10^9);
G := DirichletGroup(69);
chars := [c : c in Elements(G) | Evaluate(c, 44) eq 1 and Evaluate(c, 68) eq 1];
assert #chars eq 2;
for c in chars do
  S := CuspidalSubspace(ModularSymbols(c, 2, +1));
  T := HeckeOperator(S, 11);
  printf "chi(2) = %o  dim %o  charpoly T11: %o  minpoly: %o\n", Evaluate(c, 2), Dimension(S),
    Factorization(CharacteristicPolynomial(T)), Factorization(MinimalPolynomial(T));
end for;
quit;
