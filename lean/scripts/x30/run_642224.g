Read("search.g");
hits := ExtSearch(64, [2,2,2,4], inv -> 8 mod Product(inv) = 0);
QUIT;
