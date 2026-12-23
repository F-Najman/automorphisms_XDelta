Read("search.g");
hits := ExtSearch(320, [2,4,5], inv -> 2 mod Product(inv) = 0);
QUIT;
