Read("search.g");
hits := ExtSearch(96, [3,3,6], inv -> 9 mod Product(inv) = 0);
QUIT;
