Read("search.g");
hits := ExtSearch(96, [2,6,6], inv -> 12 mod Product(inv) = 0);
QUIT;
