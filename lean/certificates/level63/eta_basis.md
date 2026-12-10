# An explicit cusp-form basis at level 63

The level-63 curve in Proposition 9.1 has a basis consisting of seven eta quotients, one (U_3) translate, and one sum of three eta quotients. The first five forms below give the trivial-character basis for (X_0(63)), and the last four give the basis for the quadratic character of conductor 21.

Use divisor order (1,3,7,9,21,63), and write (E(r)=prod_{deltamid63}eta(delta	au)^{r_delta}).

| Form | Exponents or expression | Character |
|---|---|---|
| (F_1) | ((-1,4,1,-1,0,1)) | trivial |
| (F_2) | ((0,2,0,0,2,0)) | trivial |
| (F_3) | ((1,0,-1,1,4,-1)) | trivial |
| (F_4) | (U_3 F_1) | trivial |
| (F_5) | (H(1+R+R^2)) | trivial |
| (F_6) | ((0,1,0,0,0,3)) | quadratic |
| (F_7) | ((0,0,0,3,1,0)) | quadratic |
| (F_8) | ((0,1,3,0,0,0)) | quadratic |
| (F_9) | ((3,0,0,0,1,0)) | quadratic |

Here (H=E(0,-1,3,3,-1,0)) and (R=E(1,0,-1,-1,0,1)). The operator (U_3) takes the coefficient at (q^{3n}) to the coefficient at (q^n) and preserves the trivial-character cusp space at level 63.

The Newman modularity and Ligozat cusp formulas give the seven cusp quotients listed above. The sum of exponents for an eta quotient of weight two is (sum r_delta=4). The weight-two cusp orders for these two characters are positive integers and their sum with multiplicities (1,2,1,1,2,1) is 16. In particular every order is at most 9. Inverting the six-by-six cusp-order matrix and imposing the character condition shows that the seven quotient vectors exhaust the possibilities. The cusp orders are integers here because the cusp stabilizers act trivially for both characters. [Newman and Ligozat formulas](https://arxiv.org/abs/1311.1460)

The three summands in (F_5) are holomorphic modular forms of trivial character and are cuspidal except at denominators 3 and 21. The two cusp representatives for each denominator are (1/c) and (-1/c). The squared magnitudes of (R) at these four cusps equal one. In numerator order (1,-1), the phases as fractions of a full turn are ((2/3,1/3)) at denominator 3 and ((1/3,2/3)) at denominator 21. The Dedekind-sum calculation verifies these four phases exactly, so (1+R+R^2) vanishes there.

[The standalone Magma certificate](eta_basis.m) recomputes the original release basis upstairs and the archival normalized basis downstairs, checks the character and cusp computations, and verifies both rational change-of-basis matrices through (q^{65}). With the candidate forms written as rows in the original bases, the determinants are (288) upstairs and (3) downstairs. Since the candidate forms are cusp forms and this exceeds the weight-two Sturm bounds (32) and (16), the coefficient comparisons identify the forms.

Run the certificate with:

```sh
magma -b eta_basis.m
```

Lean constructs the seven individual eta quotients as cusp forms on the intermediate group. It supplies the two other basis directions by translation by one third as described below. [Eta quotients](../../Paper60/Level63EtaForms.lean)

## Basis via translation by one third

There is a simpler replacement for (F_4,F_5). Retain the coefficients in the classes (0) and (1) modulo 3, respectively, in (F_1). Translation by (1/3) normalizes both level-63 groups, so averaging its powers against the characters of (mathbb Z/3mathbb Z) makes both projections actual cusp forms. The certificate checks the replacement basis through (q^{65}). The change-of-basis determinants for this choice are (-96) upstairs and (-1) downstairs. The two projections are exactly the third and fourth archival base forms.

[Level63EtaTranslation.lean](../../Paper60/Level63EtaTranslation.lean) proves that the translation normalizes the intermediate group and acts on cusp forms by multiplying the (n)-th Fourier coefficient by (exp(2pi i n/3)). It constructs the two residue projections by Fourier inversion.

Lean checks the Euler-product coefficients through degree 64 and the integer basis change for the projection construction. The nine normalized forms give the complete canonical system, and their ratios generate the meromorphic function field of the compact intermediate curve. [Fourier coefficients](../../Paper60/Level63CanonicalForms.lean) · [Canonical basis](../../Paper60/Level63CuspCanonicalDivisor.lean) · [Projective ratios](../../Paper60/Level63CoordinateField.lean)

The exact Hecke calculation also checks that the four-dimensional span of (F_1,F_2,F_3,U_3 F_1) is invariant under (T_n) for (1leq nleq16), as well as under (W_7,W_9,W_{63}). The (T_n) in this range span the Hecke algebra acting on the cusp space. Indeed, the map (Tmapsto(fmapsto a_1(Tf))) is injective by commutativity and (a_1(T_n f)=a_n(f)), and its images for this range span the dual by Sturm's bound. Thus Hecke translates and these Atkin–Lehner operators alone leave one trivial-character basis direction missing.
