Read("search.g");
hits := ExtSearch(128, [2,4,8], inv -> 8 mod Product(inv) = 0);
QUIT;
