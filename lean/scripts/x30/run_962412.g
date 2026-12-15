Read("search.g");
hits := ExtSearch(96, [2,4,12], inv -> 8 mod Product(inv) = 0);
QUIT;
