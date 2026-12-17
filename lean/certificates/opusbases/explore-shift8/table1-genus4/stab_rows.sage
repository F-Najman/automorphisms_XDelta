load("stab.sage")
# row 6: (w^3-1)(w^3-28), single class
R.<w> = QQ[]
print("row6 (w^3-1)(w^3-28):", run(QQ, [([w^6-29*w^3+28], False)]))
# row 4: class1 = {0, inf, roots b^2-3b-1}, class2 = quartic
print("row4 b-proj:", run(QQ, [([w, w^2-3*w-1], True), ([w^4-w^3+5*w^2+w+1], False)]))
print("row4 simple only:", run(QQ, [([w, w^2-3*w-1], True)]))
# row 7: class1 {1,-1}, class2 octic
o = 23*w^8 - 162*w^7 + 583*w^6 - 1134*w^5 + 1488*w^4 - 1134*w^3 + 583*w^2 - 162*w + 23
print("row7:", run(QQ, [([w^2-1], False), ([o], False)]))
print("row7 octic only:", run(QQ, [([o], False)]))
print("row7 all one class:", run(QQ, [([w^2-1, o], False)]))
