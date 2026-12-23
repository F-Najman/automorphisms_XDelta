Read("search.g");
hits := ExtSearch(64, [2,8,8], inv -> 16 mod Product(inv) = 0);
QUIT;
