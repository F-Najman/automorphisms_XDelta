g := 7;
function Quads(F)
  P<x0,x1,x2,x3,x4,x5,x6> := PolynomialRing(F, 7);
  return P, [
    x0^2-8*x2^2-x4^2-16*x3*x5+24*x2*x6+16*x6^2,
    x0*x2+2*x3^2-x5^2-5*x4*x6,
    -x1*x2+x0*x3+x3*x4-x1*x6+4*x5*x6,
    -x2^2+x0*x4+2*x2*x6+3*x6^2,
    -x2*x3+x0*x5-x3*x6,
    -x3^2+x0*x6+x4*x6,
    x1^2+2*x3^2-2*x5^2-8*x4*x6,
    -x2^2+x1*x3-2*x3*x5+2*x2*x6+3*x6^2,
    -x2*x3+x1*x4-x4*x5+3*x3*x6,
    -x3^2+x1*x5-x5^2,
    -x3^2+x2*x4+x5^2+x4*x6,
    -x3*x4+x2*x5-3*x5*x6
  ];
end function;
