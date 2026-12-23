# No group of order 384 has a (2,3,8) generating vector. Order 384 forces the
# signature (2,3,8) in genus 9 (ThirtyFour.no_index_four), and the triangle group
# (2,3,8) has abelianization of order 2.
Read("search.g");
Count384 := function()
  local i, G, nab, ngen;
  nab := 0; ngen := 0;
  for i in [1..NumberSmallGroups(384)] do
    G := SmallGroup(384, i);
    if 2 mod Product(AbelianInvariants(G)) <> 0 then continue; fi;
    nab := nab + 1;
    if ExtVectors(G, [2,3,8]) <> [] then ngen := ngen + 1; Print("generated: id ", i, "\n"); fi;
  od;
  Print("groups of order 384: ", NumberSmallGroups(384), "; with abelianization of order dividing 2: ",
    nab, "; with a (2,3,8) generating vector: ", ngen, "\n");
end;
Count384();
QUIT;
