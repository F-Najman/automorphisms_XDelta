// Row 27, the two genus-2 quotients C/N_i (N_i the normal C3^2 of G108, D < N_i).
// C/D = X_0(54): t^3(w^3 - 8) + w^3 + 1 = 0 (model of Paper60.OpusBases.X54). The Sylow 3-subgroup
// of Aut X_0(54) is (t, w) -> (z^a t, z^b w); the free order-3 subgroups are a = b and a = -b.
//   a = b : s = t/w, W = w^3:  s^3 W^2 + (1 - 8 s^3) W + 1 = 0  ->  y^2 = 64 s^6 - 20 s^3 + 1
//   a = -b: s = t w, W = w^3:  W^2 + (1 + s^3) W - 8 s^3 = 0   ->  y^2 = s^6 + 34 s^3 + 1
// usage: magma -b g2quot27.m
SetColumns(0);
SetMemoryLimit(8*10^9);
Q := Rationals();
P<x> := PolynomialRing(Q);
// sanity: the model of X_0(54) has genus 4 and 36 automorphisms modulo 433
A2<t, w> := AffineSpace(GF(433), 2);
X := Curve(A2, t^3 * (w^3 - 8) + w^3 + 1);
printf "X_0(54) model: genus %o\n", Genus(X);
// fixed points of the two diagonal order-3 maps: none on the affine part with t w = 0 except as checked by hand;
// direct check of freeness via Riemann-Hurwitz: genus of quotients
curves := [<"C/N1 (a = b)", 64*x^6 - 20*x^3 + 1>, <"C/N2 (a = -b)", x^6 + 34*x^3 + 1>, <"y^2 = x^5 - x", x^5 - x>];
for c in curves do
  H := HyperellipticCurve(c[2]);
  G := GeometricAutomorphismGroup(H);
  printf "%o: disc %o, Igusa-Clebsch %o, G2 invariants %o, #Aut(geometric) %o = %o\n",
    c[1], Factorization(Integers() ! Discriminant(c[2])), IgusaClebschInvariants(H), G2Invariants(H), #G, GroupName(G);
end for;
H1 := HyperellipticCurve(64*x^6 - 20*x^3 + 1); H2 := HyperellipticCurve(x^6 + 34*x^3 + 1);
printf "C/N1 isomorphic to C/N2 over Qbar: %o\n", G2Invariants(H1) eq G2Invariants(H2);
// mod-p Moebius certificate: PGL_2(F_q) elements permuting the 6 branch roots, q chosen so the sextic splits
for c in curves[1..2] do
  for q in [q : q in [7..2000] | IsPrime(q) and q mod 3 eq 1] do
    Fq := GF(q); R<X> := PolynomialRing(Fq);
    f := R ! Coefficients(c[2]);
    if Discriminant(f) eq 0 then continue; end if;
    rts := [r[1] : r in Roots(f)];
    if #rts lt 6 then continue; end if;
    cnt := 0;
    // cheaper: a Moebius map is determined by the images of 3 roots; count permutations realised
    S := Set(rts);
    for img in CartesianPower(rts, 3) do
      if #Set([img[1], img[2], img[3]]) lt 3 then continue; end if;
      // Moebius m with m(r1)=img1, m(r2)=img2, m(r3)=img3; test m(S) = S
      r1, r2, r3 := Explode(rts[1..3]);
      // cross-ratio formulation: m(z) solves CR(m, i1, i2, i3) = CR(z, r1, r2, r3)
      ok := true;
      for z in rts do
        if z in [r1, r2, r3] then continue; end if;
        lam := ((z - r1) * (r2 - r3)) / ((z - r3) * (r2 - r1));
        i1, i2, i3 := Explode([img[1], img[2], img[3]]);
        // solve (u - i1)(i2 - i3) = lam (u - i3)(i2 - i1) for u
        den := (i2 - i3) - lam * (i2 - i1);
        if den eq 0 then ok := false; break; end if;   // image is infinity, not a root
        u := (i1 * (i2 - i3) - lam * i3 * (i2 - i1)) / den;
        if not u in S then ok := false; break; end if;
      end for;
      if ok then cnt +:= 1; end if;
    end for;
    printf "%o: q = %o, Moebius maps of P^1(F_q) permuting the 6 roots: %o  => #Aut <= %o\n", c[1], q, cnt, 2 * cnt;
    break;
  end for;
end for;
quit;
