Read("search.g");
hits := ExtSearch(192, [2,4,6], inv -> 4 mod Product(inv) = 0);
QUIT;
