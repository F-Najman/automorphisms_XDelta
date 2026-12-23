Read("search.g");
hits := ExtSearch(96, [3,4,4], inv -> 4 mod Product(inv) = 0);
QUIT;
