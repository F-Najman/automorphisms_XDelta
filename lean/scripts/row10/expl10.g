G := Group(PermList([2, 1, 6, 7, 8, 3, 4, 5, 15, 16, 17, 18, 19, 20, 9, 10, 11, 12, 13, 14, 27, 28, 29, 30, 31, 32, 21, 22, 23, 24, 25, 26]),PermList([3, 9, 1, 10, 11, 18, 21, 22, 2, 4, 5, 15, 23, 24, 12, 31, 32, 6, 30, 29, 7, 8, 13, 14, 27, 28, 25, 26, 20, 19, 16, 17]),PermList([4, 7, 10, 12, 13, 16, 18, 19, 21, 15, 23, 25, 26, 5, 27, 9, 29, 31, 32, 8, 6, 30, 28, 11, 1, 14, 3, 24, 22, 17, 2, 20]),PermList([5, 11, 8, 14, 1, 22, 24, 3, 17, 20, 2, 26, 25, 4, 32, 29, 9, 28, 27, 10, 30, 6, 31, 7, 13, 12, 19, 18, 16, 21, 23, 15]));
cone := [PermList([5, 11, 8, 14, 1, 22, 24, 3, 17, 20, 2, 26, 25, 4, 32, 29, 9, 28, 27, 10, 30, 6, 31, 7, 13, 12, 19, 18, 16, 21, 23, 15]),PermList([29, 19, 24, 17, 16, 13, 8, 7, 14, 28, 27, 30, 6, 9, 23, 5, 4, 20, 2, 18, 26, 25, 15, 3, 22, 21, 11, 10, 1, 12, 32, 31]),PermList([2, 1, 6, 7, 8, 3, 4, 5, 15, 16, 17, 18, 19, 20, 9, 10, 11, 12, 13, 14, 27, 28, 29, 30, 31, 32, 21, 22, 23, 24, 25, 26]),PermList([10, 21, 4, 15, 23, 31, 6, 30, 7, 12, 13, 27, 28, 11, 25, 2, 20, 16, 17, 22, 18, 19, 26, 5, 3, 24, 1, 14, 8, 32, 9, 29])];
clsG := ConjugacyClasses(G);
ci := g -> PositionProperty(clsG, c -> g in c);
Print("cone classes ", List(cone, ci), " orders ", List(cone, Order), "\n");
Print("product orders: c1c2c3 ", Order(cone[1]*cone[2]*cone[3]), "\n");
A := AutomorphismGroup(G);
inn := InnerAutomorphismsAutomorphismGroup(A);
Print("Aut ", Size(A), " Inn ", Size(inn), "\n");
# action of Aut on cone classes
for a in RightTransversal(A, inn) do
  Print(List(cone, c -> ci(Image(a, c))), "\n");
od;
# automorphisms phi with phi^2 = Inn(c), phi(c)=c
for i in [1..4] do
  c := cone[i];
  ic := ConjugatorAutomorphism(G, c);
  L := Filtered(Elements(A), phi -> phi^2 = ic and Image(phi, c) = c and not phi in inn);
  Print("cone ", i, " #phi with phi^2=inn(c), phi(c)=c, outer: ", Length(L), " perm of classes: ", Set(L, phi -> List(cone, c -> ci(Image(phi, c)))), "\n");
od;
z := cone[4]^2;
Print("z central ", z in Center(G), "\n");
Print(List(clsG, c -> [Order(Representative(c)), Size(c)]), "\n");
QUIT;
