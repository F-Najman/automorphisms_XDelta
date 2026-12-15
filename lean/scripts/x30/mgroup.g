Read("mgroup.data");
M := Group(gens.dia7, gens.dia11, gens.dia13, gens.W2, gens.W3, gens.W5);
Print("order M = ", Size(M), "  id ", IdGroup(M), " ", StructureDescription(M), "\n");
K := Group(gens.dia7, gens.dia11, gens.dia13);
Print("K ", Size(K), " ", StructureDescription(K), "\n");
cls := ConjugacyClasses(M);
# classes of the elliptic images, by (d, content of the form)
for d in [5, 6, 15, 30] do
  for cont in Set(List(Filtered(ell, e -> e[1] = d), e -> e[2])) do
    imgs := List(Filtered(ell, e -> e[1] = d and e[2] = cont), e -> e[3]);
    Print("d=", d, " content=", cont, " orders ", Set(List(imgs, Order)),
      " classes ", Set(List(imgs, g -> PositionProperty(cls, c -> g in c))), "\n");
  od;
od;
Print("class sizes ", List(cls, Size), "\n");
Print("class orders ", List(cls, c -> Order(Representative(c))), "\n");
Print("in K ", List(cls, c -> Representative(c) in K), "\n");
QUIT;
