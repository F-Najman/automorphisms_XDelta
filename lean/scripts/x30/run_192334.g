Read("search.g");
hits := ExtSearch(192, [3,3,4], inv -> 3 mod Product(inv) = 0);
QUIT;
