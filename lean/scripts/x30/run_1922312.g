Read("search.g");
hits := ExtSearch(192, [2,3,12], inv -> 6 mod Product(inv) = 0);
QUIT;
