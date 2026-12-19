// Full automorphism group of the canonical model modulo a prime p = 1 mod lcm(N, 24).
// usage: magma -b key:=r9 [k:=1] [pmin:=0] auto.m
SetColumns(0);
SetMemoryLimit(24*10^9);
if not assigned k then k := 1; elif Type(k) eq MonStgElt then k := StringToInteger(k); end if;
if not assigned pmin then pmin := 0; elif Type(pmin) eq MonStgElt then pmin := StringToInteger(pmin); end if;
g, Nlev, modcount, Quads := eval (Read("model_" cat key cat ".m") cat " return g, Nlev, modcount, Quads;");
L := LCM(Nlev, 24);
p := L + 1;
while not IsPrime(p) or p le pmin do p +:= L; end while;
F := GF(p, k);
P := ProjectiveSpace(F, g - 1);
R := CoordinateRing(P);
I := ideal<R | [R ! q : q in Quads]>;
C := Curve(P, I);
printf "KEY %o N %o g %o p %o k %o dim %o\n", key, Nlev, g, p, k, Dimension(C);
t := Cputime();
printf "irreducible %o\n", IsIrreducible(C);
printf "HilbertPolynomial %o\n", HilbertPolynomial(I);
G := AutomorphismGroup(C);
printf "AUT %o order %o time %o\n", key, #G, Cputime(t);
try GP := PermutationRepresentation(G); printf "GroupName %o\n", GroupName(Image(GP)); catch e; try printf "GroupName %o\n", GroupName(FPGroup(G)); catch e2; print "GroupName unavailable"; end try; end try;
quit;
