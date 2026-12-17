load("stab.sage")
R.<w> = QQ[]
print("X0(54) (w^3-8)(w^3+1):", run(QQ, [([(w^3-8)*(w^3+1)], False)], want=3))
print("octahedron {0,inf,+-1,+-i}:", run(QQ, [([w*(w^4-1)], True)], want=3))
print("4 generic pts {0,1,inf,5}:", run(QQ, [([w*(w-1)*(w-5)], True)], want=3))
