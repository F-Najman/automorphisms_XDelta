Read("search.g");
hits := ExtSearch(64, [4,4,4], inv -> 16 mod Product(inv) = 0);
QUIT;
