Read("search.g");
hits := ExtSearch(384, [2,3,8], inv -> 2 mod Product(inv) = 0);
QUIT;
