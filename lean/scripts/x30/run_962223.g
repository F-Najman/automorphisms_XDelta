Read("search.g");
hits := ExtSearch(96, [2,2,2,3], inv -> 4 mod Product(inv) = 0);
QUIT;
